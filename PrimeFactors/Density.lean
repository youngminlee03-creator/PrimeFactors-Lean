import PrimeFactors.Constants
import Mathlib.Order.Interval.Finset.Nat

/-! A real-endpoint counting argument for the last paragraph of §4. -/
noncomputable section
namespace PrimeFactors
open Filter Topology Finset
open scoped Classical

/-- The integers in (X, 2X], for nonnegative X. -/
def window (X : ℝ) : Finset ℕ := Ioc ⌊X⌋₊ ⌊2 * X⌋₊

theorem mem_window {X : ℝ} (hx : 0 ≤ X) (n : ℕ) :
    n ∈ window X ↔ X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := by
  rw [window, mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by positivity)]

theorem window_bounds {X : ℝ} (hx : 0 ≤ X) :
    X - 1 ≤ ((window X).card : ℝ) ∧ ((window X).card : ℝ) ≤ X + 1 := by
  rw [window, Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (show X ≤ 2*X by linarith))]
  constructor
  · linarith [Nat.floor_le hx, Nat.lt_floor_add_one (2 * X)]
  · linarith [Nat.floor_le (show 0 ≤ 2*X by positivity), Nat.lt_floor_add_one X]

theorem window_limit :
    Tendsto (fun X : ℝ => ((window X).card : ℝ) / X) atTop (𝓝 1) := by
  have hz : Tendsto (fun X : ℝ => 1 / X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlo : Tendsto (fun X : ℝ => 1 - 1/X) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  have hhi : Tendsto (fun X : ℝ => 1 + 1/X) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hx
    rw [le_div_iff₀ hx, sub_mul, one_mul, div_mul_cancel₀ _ hx.ne']
    exact (window_bounds hx.le).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hx
    rw [div_le_iff₀ hx, add_mul, one_mul, div_mul_cancel₀ _ hx.ne']
    exact (window_bounds hx.le).2

/-- The event used in the theorem. For m > 0 it does not require assigning
a largest prime factor to 1. -/
def Good (e : ℝ) (n m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ (n : ℝ) ^ (1 + e) < (p : ℝ)

/-- Combine the two mean values with a pointwise inequality. The lower
comparison tends to 7t, giving a strict margin over 6t for every t > 0. -/
theorem density_of_means (B : ℕ → Prop) (w L : ℝ → ℕ → ℝ) (t K : ℝ) (ht : 0 < t)
    (hw : Tendsto (fun X : ℝ => (∑ n ∈ window X, w X n) / X) atTop (𝓝 (8 * t)))
    (hL : Tendsto (fun X : ℝ => (∑ n ∈ window X, L X n) / (X * Real.log X))
      atTop (𝓝 1))
    (hpt : ∀ᶠ X : ℝ in atTop, ∀ n ∈ window X,
      (1 - t) * Real.log X + w X n * Real.log X ≤
        L X n + (if B n then (1 : ℝ) else 0) * Real.log X + K) :
    ∀ᶠ X : ℝ in atTop, 6 * t * X ≤ ((window X).filter B).card := by
  have hK : Tendsto (fun X : ℝ => K / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlim := (((window_limit.mul_const (1 - t)).add hw).sub hL).sub (window_limit.mul hK)
  have hlow := hlim.eventually_const_lt
    (show 6 * t < 1 * (1 - t) + 8 * t - 1 - 1 * 0 by linarith)
  filter_upwards [hlow, hpt, eventually_gt_atTop (1 : ℝ)] with X hX hpoint hx
  have hx0 : 0 < X := by linarith
  have hl := Real.log_pos hx
  have hs := sum_le_sum (s := window X) hpoint
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, sum_boole] at hs
  field_simp at hX
  apply le_of_mul_le_mul_right _ hl
  linarith only [hs, hX]

end PrimeFactors
