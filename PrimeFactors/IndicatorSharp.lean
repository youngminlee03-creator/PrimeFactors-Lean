import PrimeFactors.Indicator
import PrimeFactors.SmallSharp

/-! # Counting the two indicator sets with an explicit error term -/

noncomputable section
namespace PrimeFactors
open Filter Real Finset

/-- Passing from the pairs to large prime factors costs at most
`τ X + O(X / log X)`, including the rounding error in the window. -/
theorem indicator_sharp {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hw : ∃ A : ℝ, 0 < A ∧ ∀ᶠ y : ℝ in atTop,
      |(∑ l ∈ primeThrough y, rootWeight F l * Real.log l) - Real.log y| ≤ A) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop,
      ((pairSet F d X).card : ℝ) - tau d * X - D * X / log X ≤
        ((goodSet F d X).card : ℝ) := by
  obtain ⟨C, hC, hcount⟩ := indicator_count hd hdeg
  obtain ⟨A, hA, hsmall⟩ := small_sharp hd hdeg hirr hw C hC
  have ht := tau_pos hd
  refine ⟨A + 2 * |loss d C| + 1 + tau d, by positivity, ?_⟩
  filter_upwards [hcount, hsmall, eventually_gt_atTop (1 : ℝ)] with X h hs hx
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  obtain ⟨hw₁, hw₂⟩ := window_bounds hx0.le
  have hlog : log X ≤ X := by linarith [log_le_sub_one_of_pos hx0]
  have hround₁ : (X - 1) * log X ≤ ((window X).card : ℝ) * log X :=
    mul_le_mul_of_nonneg_right hw₁ hl.le
  have hround₂ : tau d * ((window X).card : ℝ) * log X ≤ tau d * (X + 1) * log X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw₂ ht.le) hl.le
  have htlog := mul_le_mul_of_nonneg_left hlog ht.le
  have hnonneg := mul_nonneg
    (mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) (goodSet F d X).card)) hl.le
  have hloss : ((window X).card : ℝ) * loss d C ≤ 2 * X * |loss d C| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hw₂, hx]) (abs_nonneg _))
  rw [sub_le_comm, le_div_iff₀ hl]
  linarith only [h.2, (abs_le.mp hs).2, hround₁, hround₂, hlog, htlog, hnonneg, hloss]

end PrimeFactors
