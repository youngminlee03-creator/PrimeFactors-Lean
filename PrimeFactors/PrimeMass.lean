import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Prime ranges in Proposition 2.1. We take as input the convergence
of the remainder in the prime sum, without using a rate of convergence.
-/

noncomputable section
namespace PrimeFactors

open Filter Topology Finset

/-- Primes strictly below the real endpoint. Integer endpoints are excluded. -/
def primeBelow (y : ℝ) := (Finset.range ⌈y⌉₊).filter Nat.Prime

/-- The half-open range `[X^a, X^b)` restricted to primes. -/
def primeBand (a b X : ℝ) := primeBelow (X ^ b) \ primeBelow (X ^ a)

theorem mem_primeBelow {p : ℕ} {y : ℝ} :
    p ∈ primeBelow y ↔ p.Prime ∧ (p : ℝ) < y := by
  rw [primeBelow, mem_filter, mem_range, Nat.lt_ceil, and_comm]

theorem mem_primeBand {a b X : ℝ} {p : ℕ} :
    p ∈ primeBand a b X ↔ p.Prime ∧ X ^ a ≤ (p : ℝ) ∧ (p : ℝ) < X ^ b := by
  rw [primeBand, mem_sdiff, mem_primeBelow, mem_primeBelow]
  exact ⟨fun ⟨⟨hp, hi⟩, hn⟩ => ⟨hp, le_of_not_gt (fun h => hn ⟨hp, h⟩), hi⟩,
    fun ⟨hp, lo, hi⟩ => ⟨⟨hp, hi⟩, fun h => not_lt_of_ge lo h.2⟩⟩

/-- The qualitative consequence of (FQ) for a weight such as `w p = ρ(p) / p`. -/
def RootMean (w : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, Tendsto (fun y : ℝ => (∑ p ∈ primeBelow y, w p) - Real.log (Real.log y))
    atTop (𝓝 c)

/-- Subtract the prime sums at the two endpoints. Their unknown constants cancel. -/
theorem band_limit {w : ℕ → ℝ} (hw : RootMean w) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun X : ℝ => ∑ p ∈ primeBand a b X, w p) atTop (𝓝 (Real.log (b / a))) := by
  obtain ⟨c, hc⟩ := hw
  have hb := ha.trans hab
  have h := ((hc.comp (tendsto_rpow_atTop hb)).sub (hc.comp (tendsto_rpow_atTop ha))).add_const
    (Real.log (b / a))
  rw [sub_self, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  have hX0 := zero_lt_one.trans hX
  have hlog := Real.log_pos hX
  have hs : primeBelow (X ^ a) ⊆ primeBelow (X ^ b) :=
    filter_subset_filter _ (range_mono (Nat.ceil_mono
      (Real.rpow_le_rpow_of_exponent_le hX.le hab.le)))
  simp only [Function.comp_apply, primeBand, sum_sdiff_eq_sub hs, Real.log_rpow hX0,
    Real.log_mul hb.ne' hlog.ne', Real.log_mul ha.ne' hlog.ne', Real.log_div hb.ne' ha.ne']
  ring

/-- For `y > 1`, the change of log log over one unit is at most log 2 / log y. -/
private lemma loglog_step {y : ℝ} (hy : 1 < y) :
    Real.log (Real.log (y + 1)) - Real.log (Real.log y) ≤ Real.log 2 / Real.log y := by
  have hy0 := zero_lt_one.trans hy
  have hlog := Real.log_pos hy
  have hlog' := Real.log_pos (show 1 < y + 1 by linarith)
  have hbound : Real.log (y + 1) ≤ Real.log 2 + Real.log y := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hy0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  rw [← Real.log_div hlog'.ne' hlog.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hlog' hlog)).trans ?_
  rw [sub_le_iff_le_add]
  refine (div_le_div_of_nonneg_right hbound hlog.le).trans_eq ?_
  rw [add_div, div_self hlog.ne']

/-- The jump of the prime sum at a prime is its weight. No sign hypothesis
on `w` or quantitative remainder in `RootMean` is needed. -/
theorem band_small {w : ℕ → ℝ} (hw : RootMean w) {a b : ℝ} (ha : 0 < a)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ X : ℝ in atTop, ∀ p ∈ primeBand a b X, w p ≤ ε := by
  obtain ⟨c, hc⟩ := hw
  have hstep : Tendsto (fun y : ℝ => y + 1) atTop atTop :=
    tendsto_atTop_mono (fun y => le_add_of_nonneg_right zero_le_one) tendsto_id
  have h := ((hc.comp hstep).sub hc).add
    ((tendsto_const_nhds (x := Real.log 2)).div_atTop Real.tendsto_log_atTop)
  rw [sub_self, zero_add] at h
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((h.eventually_lt_const hε).and (eventually_gt_atTop (1 : ℝ)))
  filter_upwards [(tendsto_rpow_atTop ha).eventually (eventually_ge_atTop M)] with X hX
  intro p hp
  obtain ⟨hprime, hlo, _⟩ := mem_primeBand.mp hp
  obtain ⟨hbound, hp1⟩ := hM p (hX.trans hlo)
  have hjump : (∑ q ∈ primeBelow ((p : ℝ) + 1), w q) =
      (∑ q ∈ primeBelow p, w q) + w p := by
    simp only [primeBelow, Nat.ceil_add_one (Nat.cast_nonneg p), Nat.ceil_natCast,
      sum_filter, sum_range_succ, if_pos hprime]
  simp only [Function.comp_apply, hjump] at hbound
  linarith [loglog_step hp1]

/-- A prime sum through `p ≤ y`, as in (FQ), suffices for the strict-endpoint
version of `RootMean`. The last integer strictly below `y` is `⌈y⌉ - 1`. -/
theorem rootMean_of_closed {w : ℕ → ℝ} {c : ℝ}
    (hc : Tendsto (fun y : ℝ =>
      (∑ p ∈ (range (⌊y⌋₊ + 1)).filter Nat.Prime, w p) - Real.log (Real.log y))
      atTop (𝓝 c)) : RootMean w := by
  let z := fun y : ℝ => (⌈y⌉₊ : ℝ) - 1
  have hz : Tendsto z atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [eventually_ge_atTop (M + 1)] with y hy
    exact le_sub_iff_add_le.mpr (hy.trans (Nat.le_ceil _))
  have hs : Tendsto (fun y : ℝ => Real.log (Real.log y) - Real.log (Real.log (z y)))
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := Real.log 2)).div_atTop
      (Real.tendsto_log_atTop.comp hz))
    · filter_upwards [hz.eventually (eventually_gt_atTop 1), eventually_ge_atTop (0 : ℝ)]
        with y hz1 hy
      have hzy : z y ≤ y := (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hy)).le
      exact sub_nonneg.mpr (Real.log_le_log (Real.log_pos hz1)
        (Real.log_le_log (zero_lt_one.trans hz1) hzy))
    · filter_upwards [hz.eventually (eventually_gt_atTop 1), eventually_gt_atTop (1 : ℝ)]
        with y hz1 hy
      have hyz : y ≤ z y + 1 := by simpa only [z, sub_add_cancel] using Nat.le_ceil y
      exact le_trans (sub_le_sub (Real.log_le_log (Real.log_pos hy)
        (Real.log_le_log (zero_lt_one.trans hy) hyz)) le_rfl) (loglog_step hz1)
  have hres := (hc.comp hz).sub hs
  rw [sub_zero] at hres
  refine ⟨c, hres.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hceil : 1 ≤ ⌈y⌉₊ := Nat.ceil_pos.mpr hy
  have hf : ⌊z y⌋₊ + 1 = ⌈y⌉₊ := by
    have he : z y = ((⌈y⌉₊ - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hceil, Nat.cast_one]
    rw [he, Nat.floor_natCast, Nat.sub_add_cancel hceil]
  simp only [Function.comp_apply, hf, primeBelow]
  ring

end PrimeFactors
end
