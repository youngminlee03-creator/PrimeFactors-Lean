import PrimeFactors.SinglePole
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Separable

/-!
# Reduction of the complete-sum input to fractions over the prime field

The product of the linear factors and the numerator obtained by clearing
denominators are fixed by Frobenius. Both therefore descend coefficientwise
to ZMod p. The sole analytic input in this file concerns a proper fraction
with a monic squarefree denominator of degree at least two.
-/

noncomputable section
namespace PrimeFactors
open Finset Polynomial

/-- The remaining complete character-sum estimate, entirely over ZMod p.
The value at every denominator root is omitted from the sum. -/
def PolynomialFractionWeil : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ψ : ZMod p → ℂ), PrimeCharacter ψ →
    ∀ A B : Polynomial (ZMod p), B.Monic → Squarefree B → IsCoprime A B →
    A.natDegree < B.natDegree → 2 ≤ B.natDegree → B.natDegree < p →
    ‖∑ x : ZMod p, if B.eval x = 0 then (0 : ℂ) else ψ (A.eval x / B.eval x)‖ ≤
      (2 * (B.natDegree : ℝ) - 2) * Real.sqrt p + 1

variable {K : Type*} [Field K]

private def poleDen (s : Finset K) : Polynomial K := ∏ z ∈ s, (X - C z)

private theorem poleDen_degree (s : Finset K) : (poleDen s).natDegree = s.card := by
  rw [poleDen, natDegree_prod_of_monic _ _ (fun z _ => monic_X_sub_C z)]
  simp

private theorem poleDen_separable (s : Finset K) : (poleDen s).Separable :=
  (separable_prod_X_sub_C_iff' (f := id)).mpr (fun _ _ _ _ h => h)

private theorem poleDen_zero (s : Finset K) (x : K) : (poleDen s).eval x = 0 ↔ x ∈ s := by
  simp [poleDen, eval_prod, prod_eq_zero_iff, sub_eq_zero]

variable [DecidableEq K]

private def poleNum (s : Finset K) (f : K → K) : Polynomial K :=
  ∑ z ∈ s, C (f z) * poleDen (s.erase z)

private theorem poleNum_degree (s : Finset K) (f : K → K) (hs : 1 ≤ s.card) :
    (poleNum s f).natDegree < s.card := by
  apply lt_of_le_of_lt _ (show s.card - 1 < s.card by omega)
  refine natDegree_sum_le_of_forall_le _ _ fun z hz => ?_
  exact (natDegree_C_mul_le _ _).trans_eq
    ((poleDen_degree _).trans (card_erase_of_mem hz))

/-- At z the sole surviving term is the residue times all the other factors. -/
private theorem poleNum_nonzero {s : Finset K} {f : K → K} (hf : IsPoleSupport f s)
    (x : K) (hx : x ∈ s) : (poleNum s f).eval x ≠ 0 := by
  rw [poleNum, eval_finset_sum, sum_eq_single_of_mem x hx]
  · rw [eval_mul, eval_C]
    exact mul_ne_zero ((hf x).mp hx) (mt (poleDen_zero _ _).mp (notMem_erase _ _))
  · intro z _ hz
    rw [eval_mul, (poleDen_zero _ _).mpr (mem_erase.mpr ⟨hz.symm, hx⟩), mul_zero]

private theorem pole_fraction_coprime {s : Finset K} {f : K → K} (hf : IsPoleSupport f s) :
    IsCoprime (poleNum s f) (poleDen s) := by
  apply IsCoprime.prod_right
  intro z hz
  apply IsCoprime.symm
  rw [(irreducible_X_sub_C z).coprime_iff_not_dvd, dvd_iff_isRoot]
  exact poleNum_nonzero hf z hz

private theorem pole_fraction_eval {s : Finset K} (f : K → K) {x : K} (hx : x ∉ s) :
    (poleNum s f).eval x / (poleDen s).eval x = poleSum s f x := by
  rw [poleNum, eval_finset_sum, div_eq_mul_inv, sum_mul, poleSum]
  refine sum_congr rfl fun z hz => ?_
  have he : poleDen s = (X - C z) * poleDen (s.erase z) :=
    (mul_prod_erase s (fun w => X - C w) hz).symm
  have hn : (poleDen (s.erase z)).eval x ≠ 0 :=
    mt (poleDen_zero _ _).mp (fun h => hx (mem_erase.mp h).2)
  rw [← div_eq_mul_inv, eval_mul, eval_C, he, eval_mul, eval_sub, eval_X, eval_C,
    mul_div_mul_right _ _ hn]

private theorem map_poleDen (σ : K →+* K) (s : Finset K) :
    (poleDen s).map σ = poleDen (s.image σ) := by
  simp only [poleDen, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    prod_image σ.injective.injOn]

private theorem map_poleNum (σ : K →+* K) (s : Finset K) (f : K → K)
    (h : ∀ x, f (σ x) = σ (f x)) :
    (poleNum s f).map σ = poleNum (s.image σ) f := by
  rw [poleNum, Polynomial.map_sum, poleNum, sum_image σ.injective.injOn]
  refine sum_congr rfl fun z _ => ?_
  rw [Polynomial.map_mul, map_C, map_poleDen, image_erase σ.injective, h]

variable {p : ℕ} [Fact p.Prime] [CharP K p]

omit [DecidableEq K] in
private theorem fixed_poly_descends (Q : Polynomial K) (h : Q.map (frobenius K p) = Q) :
    ∃ P : Polynomial (ZMod p), P.map (primeInclusion K p) = Q := by
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  intro n
  apply primeInclusion_of_fixed
  have he := congrArg (fun A : Polynomial K => A.coeff n) h
  simpa only [coeff_map, frobenius_def] using he

/-- Descent of the reduced fraction, including its exact denominator degree
and its values at all prime-field arguments. -/
theorem pole_fraction_descent {s : Finset K} {f : K → K}
    (hf : IsPoleSupport f s) (hs : 1 ≤ s.card) (hF : ∀ x, f (x ^ p) = f x ^ p) :
    ∃ A B : Polynomial (ZMod p), B.Monic ∧ Squarefree B ∧ IsCoprime A B ∧
      A.natDegree < B.natDegree ∧ B.natDegree = s.card ∧
      ∀ x : ZMod p, (B.eval x = 0 ↔ primeInclusion K p x ∈ s) ∧
        (primeInclusion K p x ∉ s →
          primeInclusion K p (A.eval x / B.eval x) = poleSum s f (primeInclusion K p x)) := by
  let σ := frobenius K p
  let j := primeInclusion K p
  have hperm : s.image σ = s := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injective s σ.injective).symm.le
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    apply (hf _).mpr
    change f (x^p) ≠ 0
    rw [hF]
    exact pow_ne_zero p ((hf x).mp hx)
  obtain ⟨A, hA⟩ := fixed_poly_descends (p := p) (poleNum s f)
    ((map_poleNum σ s f hF).trans (by rw [hperm]))
  obtain ⟨B, hB⟩ := fixed_poly_descends (p := p) (poleDen s)
    ((map_poleDen σ s).trans (by rw [hperm]))
  have hdeg : B.natDegree = s.card := by
    rw [← natDegree_map (primeInclusion K p), hB, poleDen_degree]
  refine ⟨A, B, ?_, ?_, ?_, ?_, hdeg, ?_⟩
  · rw [← monic_map_iff (f := primeInclusion K p), hB]
    exact monic_prod_of_monic _ _ (fun z _ => monic_X_sub_C z)
  · apply Polynomial.Separable.squarefree
    rw [← separable_map (primeInclusion K p), hB]
    exact poleDen_separable s
  · rw [← Polynomial.isCoprime_map (primeInclusion K p), hA, hB]
    exact pole_fraction_coprime hf
  · rw [hdeg, ← natDegree_map (primeInclusion K p), hA]
    exact poleNum_degree s f hs
  · intro x
    have hea : j (A.eval x) = (poleNum s f).eval (j x) := by
      rw [← hA, eval_map, eval₂_at_apply]
    have heb : j (B.eval x) = (poleDen s).eval (j x) := by
      rw [← hB, eval_map, eval₂_at_apply]
    constructor
    · rw [← map_eq_zero j, heb, poleDen_zero]
    · intro hx
      rw [map_div₀, hea, heb, pole_fraction_eval f hx]

/-- Reduce SimplePoleWeil to the prime-field estimate of degree ≥ 2.
The case of a single pole is proved by a finite permutation. -/
theorem simplePoleWeil_of_polynomialFraction (bw : PolynomialFractionWeil) :
    SimplePoleWeil := by
  intro p hp K hK hc he χ hχ s f hf hs hsp hF
  by_cases h1 : s.card = 1
  · rw [single_pole_norm hχ hf h1 hF, h1]
    norm_num
  obtain ⟨A, B, hb, hsq, hcop, hlt, hdeg, heval⟩ := pole_fraction_descent hf hs hF
  let ψ := fun x : ZMod p => χ (primeInclusion K p x)
  let g := fun x : ZMod p => if B.eval x = 0 then (0 : ℂ) else ψ (A.eval x / B.eval x)
  have heq : (∑ i ∈ range p, localWave χ s f (i : ℤ)) = ∑ x : ZMod p, g x := by
    rw [← sum_range_primeField]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨hz, hr⟩ := heval (i : ZMod p)
    rw [map_natCast] at hz hr
    simp only [localWave, Int.cast_natCast, g, ψ, hz]
    by_cases hi : (i : K) ∈ s
    · simp [hi]
    · simp only [if_neg hi, hr hi]
  rw [heq, ← hdeg]
  exact bw p ψ (hχ.restrict (p := p)) A B hb hsq hcop hlt (by omega) (by omega)

end PrimeFactors
end
