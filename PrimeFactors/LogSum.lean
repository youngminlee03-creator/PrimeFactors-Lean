import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-! The contribution of prime powers in Section 4, counted with multiplicity. -/

noncomputable section
namespace PrimeFactors

open Real

/-- The term called `L(n)` when `m = |F(n)|` and `Y = C * X`. -/
def small (m : ℕ) (Y : ℝ) : ℝ :=
  ∑ p ∈ m.primeFactors, if (p : ℝ) ≤ Y then (m.factorization p : ℝ) * Real.log p else 0

/-- The number of prime factors above the cutoff, counted with multiplicity. -/
def largeCount (m : ℕ) (Y : ℝ) : ℕ :=
  ∑ p ∈ m.primeFactors, if (p : ℝ) ≤ Y then 0 else m.factorization p

private lemma term_nonneg (m p : ℕ) (Y : ℝ) :
    0 ≤ if (p : ℝ) ≤ Y then (m.factorization p : ℝ) * Real.log p else 0 := by
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  · exact le_rfl

theorem small_nonneg (m : ℕ) (Y : ℝ) : 0 ≤ small m Y :=
  Finset.sum_nonneg (fun p _ => term_nonneg m p Y)

theorem small_ge_sum {m : ℕ} {s : Finset ℕ} {Y : ℝ} (hs : s ⊆ m.primeFactors)
    (hp : ∀ p ∈ s, (p : ℝ) ≤ Y) : ∑ p ∈ s, Real.log p ≤ small m Y := by
  unfold small
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun p _ _ => term_nonneg m p Y))
  refine Finset.sum_le_sum fun p h => ?_
  rw [if_pos (hp p h)]
  have hmem : p ∈ m.factorization.support := by rw [Nat.support_factorization]; exact hs h
  have hpos : 1 ≤ m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  exact le_mul_of_one_le_left (log_natCast_nonneg p) (by exact_mod_cast hpos)

/- Mathlib's logarithmic factorization identity extends to zero. We retain
the positivity hypothesis of the manuscript in both public estimates. -/
theorem log_lower {m : ℕ} {Y : ℝ} (_hm : 0 < m) (hY : 0 < Y) :
    small m Y + (largeCount m Y : ℝ) * Real.log Y ≤ Real.log m := by
  rw [log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    small, largeCount, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases h : (p : ℝ) ≤ Y
  · simp [h]
  · simp only [if_neg h, zero_add]
    exact mul_le_mul_of_nonneg_left (log_le_log hY (le_of_not_ge h)) (Nat.cast_nonneg _)

theorem log_upper {m : ℕ} {Y R : ℝ} (_hm : 0 < m)
    (hu : ∀ p ∈ m.primeFactors, Real.log p ≤ R) :
    Real.log m ≤ small m Y + (largeCount m Y : ℝ) * R := by
  rw [log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    small, largeCount, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  by_cases h : (p : ℝ) ≤ Y
  · simp [h]
  · simp only [if_neg h, zero_add]
    exact mul_le_mul_of_nonneg_left (hu p hp) (Nat.cast_nonneg _)

end PrimeFactors
end
