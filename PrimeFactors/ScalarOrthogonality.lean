import PrimeFactors.WeilReduction
import PrimeFactors.Mass

/-!
# Mean values over the scalar in a prime-field phase

Additive character orthogonality counts pairs with the same image.
For a reduced proper fraction, the degree of the denominator bounds
every fibre on the complement of its poles.
-/

noncomputable section
namespace PrimeFactors
open Finset Polynomial
open scoped ComplexConjugate

section Character

variable {K : Type*} [Field K] {χ : K → ℂ}

theorem PrimeCharacter.zero (h : PrimeCharacter χ) : χ 0 = 1 := by
  have he := h.sub 0 0
  rw [sub_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm] at he
  simpa using he

theorem PrimeCharacter.add (h : PrimeCharacter χ) (x y : K) : χ (x+y) = χ x * χ y := by
  have hn : χ (-y) = conj (χ y) := by
    simpa only [zero_sub, h.zero, one_mul] using h.sub 0 y
  simpa [hn] using h.sub x (-y)

theorem PrimeCharacter.natCast_mul (h : PrimeCharacter χ) (x : K) (a : ℕ) :
    χ ((a : K) * x) = χ x ^ a := by
  induction a with
  | zero => simp [h.zero]
  | succ a ih => rw [Nat.cast_succ, add_mul, one_mul, h.add, ih, pow_succ]

end Character

variable {p : ℕ} [Fact p.Prime] {ψ : ZMod p → ℂ}

theorem PrimeCharacter.orthogonality (h : PrimeCharacter ψ) (x y : ZMod p) :
    (∑ a ∈ range p, ψ x ^ a * conj (ψ y ^ a)) = if y = x then (p : ℂ) else 0 := by
  simp_rw [map_pow, ← mul_pow, ← h.sub, ← h.natCast_mul]
  rw [sum_range_primeField (fun z => ψ (z * (x-y)))]
  by_cases he : y = x
  · simp [he, h.zero, ZMod.card]
  rw [if_neg he]
  exact (Equiv.sum_comp (Equiv.mulRight₀ (x-y) (sub_ne_zero.mpr (Ne.symm he))) ψ).trans h.sum_zero

theorem scalar_second_moment {ι : Type*} (s : Finset ι) (f : ι → ZMod p)
    (hψ : PrimeCharacter ψ) :
    (∑ a ∈ range p, ‖∑ x ∈ s, ψ (f x) ^ a‖ ^ 2) =
      ∑ x ∈ s, ((s.filter fun y => f y = f x).card : ℝ) * p := by
  apply Complex.ofReal_injective
  simp_rw [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp_rw [hψ.orthogonality]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  push_cast
  rfl

theorem scalar_first_moment {ι : Type*} (s : Finset ι) (f : ι → ZMod p)
    (hψ : PrimeCharacter ψ) {M : ℕ} (hs : s.card ≤ p)
    (hf : ∀ z : ZMod p, (s.filter fun y => f y = z).card ≤ M) :
    (∑ a ∈ Ico 1 p, ‖∑ x ∈ s, ψ (f x) ^ a‖) ≤ (M : ℝ) * (p : ℝ) ^ (1.5 : ℝ) := by
  let v := fun a : ℕ => ‖∑ x ∈ s, ψ (f x) ^ a‖
  have hmass : (∑ a ∈ range p, v a ^ 2) ≤ (p : ℝ) * (M * (p : ℝ)) := by
    unfold v
    rw [scalar_second_moment s f hψ]
    calc
      _ ≤ ∑ _ ∈ s, (M : ℝ) * p := sum_le_sum fun _ _ =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf _)) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)
  have hsub : Ico 1 p ⊆ range p := fun _ h => mem_range.mpr (mem_Ico.mp h).2
  refine (sum_le_sum_of_subset_of_nonneg hsub (f := v) (fun _ _ _ => norm_nonneg _)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (p : ℝ) * ∑ a ∈ range p, v a ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (range p) (fun _ => (1 : ℝ)) v
    _ ≤ (p : ℝ) * (p * (M * (p : ℝ))) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (M : ℝ) * (p : ℝ)^3 := by ring
    _ ≤ (M : ℝ)^2 * (p : ℝ)^3 := by
      have hm : M ≤ M^2 := Nat.le_self_pow (by decide) _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg p),
        show (1.5 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem proper_fraction_fibres {A B : Polynomial (ZMod p)} (hcop : IsCoprime A B)
    (hdeg : A.natDegree < B.natDegree) {s : Finset (ZMod p)} (hs : ∀ x ∈ s, B.eval x ≠ 0)
    (z : ZMod p) :
    (s.filter fun y => A.eval y / B.eval y = z).card ≤ B.natDegree := by
  let P := A - C z * B
  have hP : P ≠ 0 := by
    intro he
    have hd : B ∣ A := by rw [sub_eq_zero.mp he]; exact dvd_mul_left _ _
    have hb := natDegree_eq_zero_of_isUnit (hcop.symm.isUnit_of_dvd hd)
    exact hdeg.not_ge (hb.le.trans (Nat.zero_le _))
  have hsub : (s.filter fun y => A.eval y / B.eval y = z) ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def, show P = A - C z * B from rfl,
      eval_sub, eval_mul, eval_C, sub_eq_zero]
    exact (div_eq_iff (hs y hy)).mp he
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' P).trans ((natDegree_sub_le _ _).trans
      (max_le hdeg.le (natDegree_C_mul_le _ _)))))

end PrimeFactors
