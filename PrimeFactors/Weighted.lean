import PrimeFactors.PrimeMass
import Mathlib.Tactic.Positivity

/-!
# The first logarithmic moment of the prime weights

The density argument needs an asymptotic equivalent, so a qualitative
prime-sum limit suffices. On a band [y^r, y), the logarithmic weight lies
between r log y and log y. We choose r close to 1, then telescope the
resulting inequalities down to a fixed threshold.
-/

noncomputable section
namespace PrimeFactors

open Filter Topology Real Finset

private def moment (w : ℕ → ℝ) (y : ℝ) := ∑ p ∈ primeBelow y, w p * log p

/-- Choose the same band ratio for both bounds. -/
private lemma choose_ratio {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      (1 - η) * (1 - r) < r * log (1 / r) ∧ log (1 / r) < (1 + η) * (1 - r) := by
  let r := 1 / (1 + η / 2)
  have ht : 0 < 1 + η / 2 := by positivity
  have hr : 0 < r := one_div_pos.mpr ht
  have hr1 : r < 1 := (div_lt_one ht).mpr (by linarith)
  have hrec : 1 / r = 1 + η / 2 := one_div_one_div _
  have hmul : r * (1 + η / 2) = 1 := div_mul_cancel₀ 1 ht.ne'
  have hnear : 1 - η < r := by nlinarith
  refine ⟨r, hr, hr1, ?_, ?_⟩
  · have hlog : 1 - r ≤ log (1 / r) := by
      rw [log_div one_ne_zero hr.ne', log_one]
      linarith [log_le_sub_one_of_pos hr]
    exact (mul_lt_mul_of_pos_right hnear (sub_pos.mpr hr1)).trans_le
      (mul_le_mul_of_nonneg_left hlog hr.le)
  · calc
      _ ≤ 1 / r - 1 := log_le_sub_one_of_pos (one_div_pos.mpr hr)
      _ = 1 / r * (1 - r) := by rw [mul_sub, mul_one, div_mul_cancel₀ _ hr.ne']
      _ < (1 + η) * (1 - r) := mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr hr1)

private lemma moment_band {w : ℕ → ℝ} (hn : ∀ p, 0 ≤ w p) {r y : ℝ}
    (hr1 : r < 1) (hy : 1 < y) :
    (r * ∑ p ∈ primeBand r 1 y, w p) * log y ≤ moment w y - moment w (y ^ r) ∧
    moment w y - moment w (y ^ r) ≤ (∑ p ∈ primeBand r 1 y, w p) * log y := by
  have hy0 := zero_lt_one.trans hy
  have hz : y ^ r ≤ y := (rpow_le_rpow_of_exponent_le hy.le hr1.le).trans_eq (rpow_one y)
  have hs : primeBelow (y ^ r) ⊆ primeBelow y :=
    filter_subset_filter _ (range_mono (Nat.ceil_mono hz))
  have heq : moment w y - moment w (y ^ r) = ∑ p ∈ primeBand r 1 y, w p * log p := by
    rw [moment, moment, primeBand, rpow_one, sum_sdiff_eq_sub hs]
  rw [heq, mul_comm r, mul_assoc, ← log_rpow hy0, sum_mul, sum_mul]
  constructor
  · refine sum_le_sum fun p hp => ?_
    exact mul_le_mul_of_nonneg_left
      (log_le_log (rpow_pos_of_pos hy0 r) (mem_primeBand.mp hp).2.1) (hn p)
  · refine sum_le_sum fun p hp => ?_
    obtain ⟨hprime, _, hlt⟩ := mem_primeBand.mp hp
    rw [rpow_one] at hlt
    exact mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr hprime.pos) hlt.le) (hn p)

/-- A single band contributes at most η times its logarithmic length to
the absolute error. The estimate is uniform in its upper endpoint. -/
private lemma moment_step {w : ℕ → ℝ} (hw : RootMean w) (hn : ∀ p, 0 ≤ w p)
    {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ y : ℝ in atTop,
      |(moment w y - log y) - (moment w (y ^ r) - log (y ^ r))| ≤
        η * (log y - log (y ^ r)) := by
  obtain ⟨r, hr, hr1, hl, hu⟩ := choose_ratio hη
  have hb := band_limit hw hr hr1
  refine ⟨r, hr, hr1, ?_⟩
  filter_upwards [(hb.const_mul r).eventually_const_lt hl, hb.eventually_lt_const hu,
    eventually_gt_atTop (1 : ℝ)] with y hlo hhi hy
  obtain ⟨hlow, hhigh⟩ := moment_band hn hr1 hy
  have h1 := (mul_le_mul_of_nonneg_right hlo.le (log_nonneg hy.le)).trans hlow
  have h2 := hhigh.trans (mul_le_mul_of_nonneg_right hhi.le (log_nonneg hy.le))
  rw [log_rpow (zero_lt_one.trans hy), abs_le]
  constructor <;> linarith only [h1, h2]

/-- Telescope until the remaining argument is bounded. Above the
threshold, replacing y by y^r drops log y by at least one, so induction
on an integer upper bound for log y suffices. -/
private lemma moment_error {w : ℕ → ℝ} (hw : RootMean w) (hn : ∀ p, 0 ≤ w p)
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, ∀ y : ℝ, 1 ≤ y → |moment w y - log y| ≤ B + η * log y := by
  obtain ⟨r, hr, hr1, hstep⟩ := moment_step hw hn hη
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hstep.and
    (tendsto_log_atTop.eventually_ge_atTop (1 / (1 - r))))
  let B := moment w M + log M
  have ht (p : ℕ) : 0 ≤ w p * log p := mul_nonneg (hn p) (log_natCast_nonneg p)
  have hbase (y : ℝ) (hy : 1 ≤ y) (h : y ≤ M) :
      |moment w y - log y| ≤ B + η * log y := by
    have hpos : 0 ≤ moment w y := sum_nonneg fun p _ => ht p
    have hle : moment w y ≤ moment w M := sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (range_mono (Nat.ceil_mono h))) (fun p _ _ => ht p)
    have hlog := log_le_log (zero_lt_one.trans_le hy) h
    have hη' := mul_nonneg hη.le (log_nonneg hy)
    unfold B
    rw [abs_le]
    constructor <;> linarith [log_nonneg hy]
  have hdrop (y : ℝ) (hy : 1 ≤ y) (h : M ≤ y) : 1 ≤ log y - log (y ^ r) := by
    have hle := (div_le_iff₀ (sub_pos.mpr hr1)).mp (hM y h).2
    rw [log_rpow (zero_lt_one.trans_le hy)]
    linarith
  have hrec (k : ℕ) : ∀ y : ℝ, 1 ≤ y → log y ≤ k →
      |moment w y - log y| ≤ B + η * log y := by
    induction k with
    | zero =>
        intro y hy hky
        rcases le_total y M with h | h
        · exact hbase y hy h
        · have hz := log_nonneg (one_le_rpow hy hr.le)
          simp only [Nat.cast_zero] at hky
          linarith [hdrop y hy h]
    | succ k ih =>
        intro y hy hky
        rcases le_total y M with h | h
        · exact hbase y hy h
        · rw [Nat.cast_succ] at hky
          have hz := ih (y ^ r) (one_le_rpow hy hr.le) (by linarith [hdrop y hy h])
          calc
            _ ≤ |(moment w y - log y) - (moment w (y ^ r) - log (y ^ r))| +
                |moment w (y ^ r) - log (y ^ r)| := by
                  simpa only [sub_zero] using abs_sub_le (moment w y - log y)
                    (moment w (y ^ r) - log (y ^ r)) 0
            _ ≤ η * (log y - log (y ^ r)) + (B + η * log (y ^ r)) :=
              add_le_add (hM y h).1 hz
            _ = _ := by ring
  exact ⟨B, fun y hy => hrec ⌈log y⌉₊ y hy (Nat.le_ceil _)⟩

/-- First logarithmic moment of nonnegative prime weights. The
qualitative convergence in `RootMean` implies the normalized limit 1. -/
theorem weighted_limit {w : ℕ → ℝ} (hw : RootMean w) (hn : ∀ p, 0 ≤ w p) :
    Tendsto (fun y : ℝ => (∑ p ∈ primeBelow y, w p * Real.log p) / Real.log y)
      atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨B, hB⟩ := moment_error hw hn (half_pos hε)
  have hsmall := (tendsto_const_nhds (x := B)).div_atTop tendsto_log_atTop
  filter_upwards [hsmall.eventually_lt_const (half_pos hε),
    eventually_gt_atTop (1 : ℝ)] with y hsmall' hy
  have hl := log_pos hy
  change dist (moment w y / log y) 1 < ε
  rw [Real.dist_eq, div_sub_one hl.ne', abs_div, abs_of_pos hl, div_lt_iff₀ hl]
  exact (hB y hy.le).trans_lt (by linarith only [(div_lt_iff₀ hl).mp hsmall'])

end PrimeFactors
end
