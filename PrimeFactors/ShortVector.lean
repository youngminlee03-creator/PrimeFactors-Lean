import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short polynomials and their norms in Lemma 3.1

Two polynomials with coefficients in {0,…,⌊2B⌋} agree upon evaluation
modulo p. Their difference P has degree less than d and coefficients
of absolute value at most 2B. For a fixed algebraic integer θ, evaluation
of P at each complex embedding costs at most a constant times B.
-/

noncomputable section
namespace PrimeFactors
open Finset Polynomial NumberField

private def digitPolynomial {d N : ℕ} (v : Fin d → Fin N) : ℤ[X] :=
  ∑ i : Fin d, monomial (i : ℕ) ((v i).val : ℤ)

private theorem digit_coeff {d N : ℕ} (v : Fin d → Fin N) (i : Fin d) :
    (digitPolynomial v).coeff i.val = (v i).val := by
  rw [digitPolynomial, finset_sum_coeff, sum_eq_single_of_mem i (mem_univ _),
    coeff_monomial, if_pos rfl]
  intro j _ hji
  rw [coeff_monomial, if_neg (fun he => hji (Fin.ext he))]

private theorem digit_coeff_ge {d N i : ℕ} (v : Fin d → Fin N) (hi : d ≤ i) :
    (digitPolynomial v).coeff i = 0 := by
  rw [digitPolynomial, finset_sum_coeff]
  refine sum_eq_zero fun j _ => ?_
  rw [coeff_monomial, if_neg (j.isLt.trans_le hi).ne]

private theorem digit_degree {d N : ℕ} (hd : 2 ≤ d) (v : Fin d → Fin N) :
    (digitPolynomial v).natDegree < d := by
  refine lt_of_le_of_lt (b := d - 1) ?_ (by omega)
  exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => digit_coeff_ge v (by omega)

private theorem digit_bound {d : ℕ} {B : ℝ} (hB : 1 ≤ B)
    (v : Fin d → Fin (⌊2 * B⌋₊ + 1)) (i : ℕ) :
    0 ≤ ((digitPolynomial v).coeff i : ℝ) ∧ ((digitPolynomial v).coeff i : ℝ) ≤ 2 * B := by
  rcases lt_or_ge i d with hi | hi
  · rw [digit_coeff v ⟨i,hi⟩, Int.cast_natCast]
    exact ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr (Nat.le_of_lt_succ (v ⟨i,hi⟩).isLt)).trans
      (Nat.floor_le (by linarith))⟩
  · rw [digit_coeff_ge v hi, Int.cast_zero]
    exact ⟨le_rfl, by linarith⟩

/-- The polynomial P represents the element t+u. Evaluation at any integer
r suffices, in particular at the scaled residue a rₚ from Lemma 3.1. -/
theorem short_polynomial {p d : ℕ} {B : ℝ} (hp : p.Prime) (hd : 2 ≤ d)
    (hB : 1 ≤ B) (hsize : (p : ℝ) < 2 * B ^ d) (r : ℤ) :
    ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree < d ∧
      (∀ i, |(P.coeff i : ℝ)| ≤ 2 * B) ∧ (p : ℤ) ∣ P.eval r := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let N := ⌊2 * B⌋₊ + 1
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin d → Fin N) := by
    rw [ZMod.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hN : 2 * B < (N : ℝ) := by
      simpa only [N, Nat.cast_add_one] using Nat.lt_floor_add_one (2 * B)
    have hb := zero_lt_one.trans_le hB
    have hpN : (p : ℝ) < (N : ℝ) ^ d := calc
      _ < 2 * B ^ d := hsize
      _ ≤ (2 : ℝ) ^ d * B ^ d := mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
      _ = (2 * B) ^ d := (mul_pow _ _ _).symm
      _ < _ := pow_lt_pow_left₀ hN (by positivity) (by omega)
    exact_mod_cast hpN
  let imageAt (v : Fin d → Fin N) : ZMod p := ((digitPolynomial v).eval r : ℤ)
  obtain ⟨v, w, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt imageAt hcard
  refine ⟨digitPolynomial v - digitPolynomial w, ?_,
    (natDegree_sub_le _ _).trans_lt (max_lt (digit_degree hd v) (digit_degree hd w)), ?_, ?_⟩
  · intro hz
    have heq := sub_eq_zero.mp hz
    apply hne
    funext i
    have hi := congrArg (fun P : ℤ[X] => P.coeff i.val) heq
    simp only [digit_coeff, Int.natCast_inj] at hi
    exact Fin.ext hi
  · intro i
    rw [coeff_sub, Int.cast_sub, abs_le]
    obtain ⟨hv, hv'⟩ := digit_bound hB v i
    obtain ⟨hw, hw'⟩ := digit_bound hB w i
    constructor <;> linarith
  · rw [eval_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact he

/-- The constant term and the complementary polynomial are the two
parts of P in the notation of the manuscript. -/
theorem split_short_polynomial {P : ℤ[X]} {d p : ℕ} {B : ℝ} {r : ℤ}
    (hP : P ≠ 0) (hdeg : P.natDegree < d) (hc : ∀ i, |(P.coeff i : ℝ)| ≤ 2 * B)
    (he : (p : ℤ) ∣ P.eval r) :
    ∃ (t : ℤ) (u : ℤ[X]), P = C t + u ∧ u.coeff 0 = 0 ∧ u.natDegree < d ∧
      (t ≠ 0 ∨ u ≠ 0) ∧ |(t : ℝ)| ≤ 2 * B ∧
      (∀ i, |(u.coeff i : ℝ)| ≤ 2 * B) ∧ (p : ℤ) ∣ t + u.eval r := by
  let t := P.coeff 0
  let u := P - C t
  have hu : u.coeff 0 = 0 := by simp [u,t]
  have hsplit : P = C t + u := (add_sub_cancel _ _).symm
  refine ⟨t, u, hsplit, hu, ?_, ?_, hc 0, ?_, ?_⟩
  · exact (natDegree_sub_le _ _).trans_lt
      (max_lt hdeg (by rw [natDegree_C]; exact (Nat.zero_le _).trans_lt hdeg))
  · by_cases ht : t = 0
    · exact Or.inr fun h => hP (by rw [hsplit,ht,h]; simp)
    · exact Or.inl ht
  · intro i
    by_cases hi : i = 0
    · rw [hi, hu, Int.cast_zero, abs_zero]
      exact (abs_nonneg _).trans (hc 0)
    · simpa only [u, coeff_sub, coeff_C, if_neg hi, sub_zero] using hc i
  · rwa [hsplit, eval_add, eval_C] at he

section Norm

variable {K : Type*} [Field K] [NumberField K]

/-- A nonzero polynomial of degree below that of θ cannot vanish at θ. -/
theorem short_polynomial_norm_ne_zero {θ : 𝓞 K} {P : Polynomial ℤ} (hP : P ≠ 0)
    (hdeg : P.natDegree < (minpoly ℤ θ).natDegree) :
    Algebra.norm ℤ (aeval θ P) ≠ 0 := by
  apply Algebra.norm_ne_zero_iff.mpr
  intro hz
  exact hdeg.not_ge (natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd θ.isIntegral hz) hP)

/-- An integral norm in absolute value equals the product of the complex
absolute values over all embeddings, with conjugate embeddings separate. -/
private theorem absolute_norm_product (x : 𝓞 K) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (x : K)‖ := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : K)
  rw [← Algebra.coe_norm_int, eq_ratCast, Rat.cast_intCast] at h
  rw [← Complex.norm_intCast, h, norm_prod]

private def embeddingFactor (θ : 𝓞 K) (d : ℕ) (σ : K →ₐ[ℚ] ℂ) : ℝ :=
  1 + ∑ i ∈ range d, 2 * ‖σ (θ : K)‖ ^ i

private theorem embedding_bound {θ : 𝓞 K} {d : ℕ} {B : ℝ} {P : Polynomial ℤ}
    (hB : 1 ≤ B) (hdeg : P.natDegree < d) (hc : ∀ i, |(P.coeff i : ℝ)| ≤ 2 * B)
    (σ : K →ₐ[ℚ] ℂ) :
    ‖σ ((aeval θ P : 𝓞 K) : K)‖ ≤ embeddingFactor θ d σ * B := by
  have hb := zero_lt_one.trans_le hB
  rw [embeddingFactor, add_mul, one_mul]
  refine le_trans ?_ (le_add_of_nonneg_left hb.le)
  rw [RingOfIntegers.coe_eq_algebraMap, aeval_eq_sum_range' hdeg θ, map_sum, map_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  simp only [zsmul_eq_mul, map_mul, map_intCast, map_pow, norm_mul,
    Complex.norm_intCast, norm_pow, RingOfIntegers.coe_eq_algebraMap]
  refine (mul_le_mul_of_nonneg_right (hc i) (by positivity)).trans_eq ?_
  ring

/-- Uniform in the short polynomial and in B. The constant is a fixed
product depending on θ and the degree of K only. -/
theorem short_polynomial_norm_bound (θ : 𝓞 K) {d : ℕ} (hd : Module.finrank ℚ K = d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (P : Polynomial ℤ), 1 ≤ B → P.natDegree < d →
      (∀ i, |(P.coeff i : ℝ)| ≤ 2 * B) →
      |((Algebra.norm ℤ (aeval θ P) : ℤ) : ℝ)| ≤ C * B ^ d := by
  refine ⟨∏ σ : K →ₐ[ℚ] ℂ, embeddingFactor θ d σ, ?_, ?_⟩
  · refine prod_pos fun σ _ => ?_
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => by positivity)
  intro B P hB hdeg hc
  rw [absolute_norm_product]
  refine (prod_le_prod (fun _ _ => norm_nonneg _)
    (fun σ _ => embedding_bound (θ := θ) hB hdeg hc σ)).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ, AlgHom.card, hd]

end Norm
end PrimeFactors
