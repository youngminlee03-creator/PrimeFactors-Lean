import PrimeFactors.Sparse

/-!
# Recovering the prime bands from a first logarithmic moment

The limit for the weighted sum through y suffices. After moving to a strict
cutoff, the normalized logarithmic mass of [X^a, X^b) tends to b−a.
Dividing by the endpoint exponents brackets the unweighted sum between
two approximations to log(b/a). Bisecting the exponent interval halves
their combined gap exactly, so finite induction proves the band limit.
-/

noncomputable section
namespace PrimeFactors
open Filter Topology Real Finset

/-- First logarithmic moment with a closed cutoff. -/
def FirstMoment (w : ℕ → ℝ) : Prop :=
  Tendsto (fun X : ℝ => (∑ p ∈ primeThrough X, w p * Real.log p) / Real.log X)
    atTop (𝓝 1)

/-- A constant rescaling of the argument does not change a logarithmically
normalized limit. -/
private theorem rescale_log_limit {f : ℝ → ℝ} {C L : ℝ} (hc : 0 < C)
    (hf : Tendsto (fun y : ℝ => f y / log y) atTop (𝓝 L)) :
    Tendsto (fun X : ℝ => f (C * X) / log X) atTop (𝓝 L) := by
  have hcx : Tendsto (fun X : ℝ => C * X) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
  have hr : Tendsto (fun X : ℝ => log (C * X) / log X) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := log C)).div_atTop tendsto_log_atTop).add_const 1
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hx
    rw [log_mul hc.ne' (zero_lt_one.trans hx).ne', add_div, div_self (log_pos hx).ne']
  have h := (hf.comp hcx).mul hr
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hcx.eventually (eventually_gt_atTop 1)] with X hx
  exact div_mul_div_cancel₀ (log_pos hx).ne'

theorem weighted_through_of_moment {F : Polynomial ℤ} {C : ℝ}
    (hw : FirstMoment (rootWeight F)) (hc : 0 < C) :
    Tendsto (fun X : ℝ => (∑ p ∈ primeThrough (C * X), rootWeight F p * log p) / log X)
      atTop (𝓝 1) :=
  rescale_log_limit (f := fun y => ∑ p ∈ primeThrough y, rootWeight F p * log p) hc hw

/-- Squeeze the strict cutoff between the closed cutoffs X/2 and X. -/
theorem weighted_below_of_moment {w : ℕ → ℝ} (hw : FirstMoment w) (hn : ∀ p, 0 ≤ w p) :
    Tendsto (fun X : ℝ => (∑ p ∈ primeBelow X, w p * log p) / log X) atTop (𝓝 1) := by
  have hhalf := rescale_log_limit (f := fun y => ∑ p ∈ primeThrough y, w p * log p)
    (C := 1 / 2) (by norm_num) hw
  have h0 (p : ℕ) : 0 ≤ w p * log p := mul_nonneg (hn p) (log_natCast_nonneg p)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hhalf hw ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hx
    refine div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_
      (fun p _ _ => h0 p)) (log_pos hx).le
    intro p hp
    obtain ⟨hpp, hle⟩ := (mem_primeThrough (by linarith : 0 ≤ 1 / 2 * X)).mp hp
    exact mem_primeBelow.mpr ⟨hpp, hle.trans_lt (by linarith)⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hx
    refine div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_
      (fun p _ _ => h0 p)) (log_pos hx).le
    intro p hp
    obtain ⟨hpp, hlt⟩ := mem_primeBelow.mp hp
    exact (mem_primeThrough (zero_lt_one.trans hx).le).mpr ⟨hpp, hlt.le⟩

private def scaledMoment (w : ℕ → ℝ) (a X : ℝ) : ℝ :=
  (∑ p ∈ primeBelow (X ^ a), w p * log p) / log X

private lemma scaledMoment_limit {w : ℕ → ℝ} (hw : FirstMoment w)
    (hn : ∀ p, 0 ≤ w p) {a : ℝ} (ha : 0 < a) :
    Tendsto (scaledMoment w a) atTop (𝓝 a) := by
  have h := ((weighted_below_of_moment hw hn).comp (tendsto_rpow_atTop ha)).mul_const a
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hx
  have hl := log_pos hx
  simp only [Function.comp_apply, scaledMoment, log_rpow (zero_lt_one.trans hx)]
  field_simp

private lemma nested_below {a b X : ℝ} (hab : a ≤ b) (hx : 1 < X) :
    primeBelow (X ^ a) ⊆ primeBelow (X ^ b) :=
  filter_subset_filter _ (range_mono (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hx.le hab)))

/-- Endpoint comparison for one band. -/
private theorem band_moment_bounds {w : ℕ → ℝ} (hn : ∀ p, 0 ≤ w p) {a b X : ℝ}
    (ha : 0 < a) (hab : a < b) (hx : 1 < X) :
    (scaledMoment w b X - scaledMoment w a X) / b ≤ ∑ p ∈ primeBand a b X, w p ∧
    (∑ p ∈ primeBand a b X, w p) ≤ (scaledMoment w b X - scaledMoment w a X) / a := by
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  have hdiff : scaledMoment w b X - scaledMoment w a X =
      (∑ p ∈ primeBand a b X, w p * log p) / log X := by
    rw [scaledMoment, scaledMoment, primeBand, sum_sdiff_eq_sub (nested_below hab.le hx), sub_div]
  rw [hdiff, div_le_iff₀ (ha.trans hab), div_le_iff₀ hl, le_div_iff₀ ha, le_div_iff₀ hl,
    mul_assoc, mul_assoc, ← log_rpow hx0, ← log_rpow hx0, sum_mul, sum_mul]
  constructor
  · refine sum_le_sum fun p hp => ?_
    obtain ⟨hprime, _, hlt⟩ := mem_primeBand.mp hp
    exact mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr hprime.pos) hlt.le) (hn p)
  · refine sum_le_sum fun p hp => ?_
    exact mul_le_mul_of_nonneg_left
      (log_le_log (rpow_pos_of_pos hx0 _) (mem_primeBand.mp hp).2.1) (hn p)

/-- Difference between the two endpoint approximations. -/
private def endpointGap (a b : ℝ) : ℝ := (b - a) / a - (b - a) / b

private lemma band_error_once {w : ℕ → ℝ} (hw : FirstMoment w) (hn : ∀ p, 0 ≤ w p)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      |(∑ p ∈ primeBand a b X, w p) - log (b / a)| < endpointGap a b + ε := by
  have hb := ha.trans hab
  have hdiff := (scaledMoment_limit hw hn hb).sub (scaledMoment_limit hw hn ha)
  have hmax : log (b / a) ≤ (b - a) / a := by
    rw [sub_div, div_self ha.ne']
    exact log_le_sub_one_of_pos (div_pos hb ha)
  have hmin : (b - a) / b ≤ log (b / a) := by
    have h := log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at h
    rw [sub_div, div_self hb.ne', log_div hb.ne' ha.ne']
    linarith
  filter_upwards [(hdiff.div_const b).eventually_const_lt (sub_lt_self _ hε),
    (hdiff.div_const a).eventually_lt_const (lt_add_of_pos_right _ hε),
    eventually_gt_atTop (1 : ℝ)] with X hlo hhi hx
  obtain ⟨hl,hu⟩ := band_moment_bounds hn ha hab hx
  unfold endpointGap
  rw [abs_lt]
  constructor <;> linarith only [hmax,hmin,hlo,hhi,hl,hu]

private lemma split_band_error (w : ℕ → ℝ) {a m b X : ℝ}
    (ha : 0 < a) (ham : a < m) (hmb : m < b) (hx : 1 < X) :
    (∑ p ∈ primeBand a b X, w p) - log (b / a) =
      ((∑ p ∈ primeBand a m X, w p) - log (m / a)) +
      ((∑ p ∈ primeBand m b X, w p) - log (b / m)) := by
  have hm := ha.trans ham
  have hb := hm.trans hmb
  rw [primeBand, primeBand, primeBand, sum_sdiff_eq_sub (nested_below (ham.trans hmb).le hx),
    sum_sdiff_eq_sub (nested_below ham.le hx), sum_sdiff_eq_sub (nested_below hmb.le hx),
    log_div hb.ne' ha.ne', log_div hm.ne' ha.ne', log_div hb.ne' hm.ne']
  ring

/-- At the midpoint both subintervals have length (b−a)/2 and their
middle endpoint terms cancel. No limit over a varying number of sums
is needed, since n is fixed before X tends to infinity. -/
private lemma band_error_bisect {w : ℕ → ℝ} (hw : FirstMoment w) (hn : ∀ p, 0 ≤ w p)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, |(∑ p ∈ primeBand a b X, w p) - log (b / a)| <
      endpointGap a b / 2 ^ n + ε := by
  induction n generalizing a b ε with
  | zero => simpa only [pow_zero, div_one] using band_error_once hw hn ha hab hε
  | succ n ih =>
    let m := (a + b) / 2
    have ham : a < m := by unfold m; linarith
    have hmb : m < b := by unfold m; linarith
    have hgap : endpointGap a m + endpointGap m b = endpointGap a b / 2 := by
      unfold endpointGap m
      ring
    filter_upwards [ih ha ham (half_pos hε), ih (ha.trans ham) hmb (half_pos hε),
      eventually_gt_atTop (1 : ℝ)] with X hl hr hx
    rw [split_band_error w ha ham hmb hx]
    refine (abs_add_le _ _).trans_lt ((add_lt_add hl hr).trans_eq ?_)
    rw [pow_succ, add_add_add_comm, ← add_div, hgap]
    ring

/-- A first logarithmic moment suffices to recover the limiting mass of
every half-open interval [X^a, X^b) with 0 < a < b. -/
theorem band_limit_of_moment {w : ℕ → ℝ} (hw : FirstMoment w) (hn : ∀ p, 0 ≤ w p)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun X : ℝ => ∑ p ∈ primeBand a b X, w p) atTop (𝓝 (log (b / a))) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hgap : Tendsto (fun n : ℕ => endpointGap a b / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n,hn'⟩ := (hgap.eventually_lt_const (half_pos hε)).exists
  filter_upwards [band_error_bisect hw hn ha hab n (half_pos hε)] with X hX
  rw [Real.dist_eq]
  exact hX.trans (by linarith only [hn'])

/-- The unweighted sum is o(log X). For a fixed tolerance, separate a
fixed finite prefix and use the factor log p on every remaining term. -/
theorem weight_below_of_moment {w : ℕ → ℝ} (hw : FirstMoment w) (hn : ∀ p, 0 ≤ w p) :
    Tendsto (fun y : ℝ => (∑ p ∈ primeBelow y, w p) / log y) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let M := exp (1 / (ε / 2))
  have hsmall := (tendsto_const_nhds (x := ∑ p ∈ primeBelow M, w p)).div_atTop
    tendsto_log_atTop
  have h := ((weighted_below_of_moment hw hn).const_mul (ε / 2)).add hsmall
  rw [mul_one, add_zero] at h
  filter_upwards [h.eventually_lt_const (half_lt_self hε), eventually_ge_atTop M,
    eventually_gt_atTop (1 : ℝ)] with y hbound hM hy
  have hl := log_pos hy
  have h₀ : 0 ≤ (∑ p ∈ primeBelow y, w p) / log y :=
    div_nonneg (sum_nonneg fun p _ => hn p) hl.le
  have hs : primeBelow M ⊆ primeBelow y :=
    filter_subset_filter _ (range_mono (Nat.ceil_mono hM))
  rw [dist_zero_right, Real.norm_of_nonneg h₀]
  refine lt_of_le_of_lt ?_ hbound
  rw [← sum_sdiff (f := w) hs, add_div, ← mul_div_assoc]
  refine add_le_add (div_le_div_of_nonneg_right ?_ hl.le) le_rfl
  rw [Finset.mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (t := primeBelow M))
    (fun p _ _ => mul_nonneg (half_pos hε).le (mul_nonneg (hn p) (log_natCast_nonneg p))))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hy', hm⟩ := mem_sdiff.mp hp
  have hpM : M ≤ (p : ℝ) := le_of_not_gt
    (fun hlt => hm (mem_primeBelow.mpr ⟨(mem_primeBelow.mp hy').1, hlt⟩))
  have hlog := log_le_log (exp_pos _) hpM
  rw [log_exp] at hlog
  rw [mul_left_comm]
  exact le_mul_of_one_le_right (hn p) ((div_le_iff₀' (half_pos hε)).mp hlog)

private lemma root_weight_nonneg (F : Polynomial ℤ) (p : ℕ) : 0 ≤ rootWeight F p :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- A strict upper cutoff 2 C X bounds a closed cutoff C X. -/
private lemma through_zero {f : ℕ → ℝ} {C : ℝ} {D : ℝ → ℝ} (hc : 0 < C)
    (hn : ∀ p, 0 ≤ f p) (hD : ∀ᶠ X in atTop, 0 ≤ D X)
    (h : Tendsto (fun X : ℝ => (∑ p ∈ primeBelow (2 * C * X), f p) / D X)
      atTop (𝓝 0)) :
    Tendsto (fun X : ℝ => (∑ p ∈ primeThrough (C * X), f p) / D X) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hD] with X hd
    exact div_nonneg (sum_nonneg fun p _ => hn p) hd
  · filter_upwards [hD, eventually_gt_atTop (0 : ℝ)] with X hd hx
    refine div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hn p)) hd
    intro p hp
    obtain ⟨hprime, hle⟩ := (mem_primeThrough (mul_pos hc hx).le).mp hp
    exact mem_primeBelow.mpr ⟨hprime,
      hle.trans_lt (mul_lt_mul_of_pos_right (by linarith) hx)⟩

theorem sparse_weights_of_moment {F : Polynomial ℤ} {C : ℝ}
    (hw : FirstMoment (rootWeight F)) (hc : 0 < C) :
    Tendsto (fun X : ℝ => (∑ p ∈ primeThrough (C * X), rootWeight F p) / log X)
      atTop (𝓝 0) := by
  refine through_zero (D := log) hc (root_weight_nonneg F)
    (tendsto_log_atTop.eventually_ge_atTop 0) ?_
  exact rescale_log_limit (f := fun y => ∑ p ∈ primeBelow y, rootWeight F p)
    (by positivity) (weight_below_of_moment hw (root_weight_nonneg F))

/-- For a prime below y, the multiplier p in ρ(p) = p w(p) costs at most
y^a below the band and at most y inside it. -/
private lemma roots_by_band (F : Polynomial ℤ) (a : ℝ) {y : ℝ} (hy : 1 < y) :
    (∑ p ∈ primeBelow y, (rho F p : ℝ)) / y ≤
      (∑ p ∈ primeBand a 1 y, rootWeight F p) +
      (∑ p ∈ primeBelow y, rootWeight F p) / y ^ (1 - a) := by
  have hy0 := zero_lt_one.trans hy
  have hs : primeBand a 1 y ⊆ primeBelow y := by
    rw [primeBand, rpow_one]
    exact sdiff_subset
  have he : (∑ p ∈ primeBelow y, if p ∈ primeBand a 1 y then rootWeight F p else 0) =
      ∑ p ∈ primeBand a 1 y, rootWeight F p := by
    rw [sum_ite_mem, Finset.inter_eq_right.mpr hs]
  rw [div_le_iff₀ hy0, add_mul, rpow_sub hy0, rpow_one, div_div_eq_mul_div,
    div_mul_cancel₀ _ hy0.ne', ← he, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hprime, hlt⟩ := mem_primeBelow.mp hp
  have hweight := root_weight_nonneg F p
  have hpw : rootWeight F p * (p : ℝ) = rho F p :=
    div_mul_cancel₀ _ (Nat.cast_pos.mpr hprime.pos).ne'
  rw [← hpw]
  by_cases h : p ∈ primeBand a 1 y
  · rw [if_pos h]
    exact (mul_le_mul_of_nonneg_left hlt.le hweight).trans
      (le_add_of_nonneg_right (mul_nonneg hweight (rpow_pos_of_pos hy0 a).le))
  · rw [if_neg h, zero_mul, zero_add]
    refine mul_le_mul_of_nonneg_left (le_of_not_gt fun hgt => h ?_) hweight
    exact mem_primeBand.mpr ⟨hprime, hgt.le, by rwa [rpow_one]⟩

private theorem roots_below_of_moment {F : Polynomial ℤ} (hw : FirstMoment (rootWeight F)) :
    Tendsto (fun y : ℝ => (∑ p ∈ primeBelow y, (rho F p : ℝ)) / y) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let a := exp (-(ε / 2))
  have ha : 0 < a := exp_pos _
  have ha1 : a < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (half_pos hε))
  have hlog : log (1 / a) < ε := by
    unfold a
    rw [one_div, log_inv, log_exp, neg_neg]
    exact half_lt_self hε
  have hlow : Tendsto (fun y : ℝ => (∑ p ∈ primeBelow y, rootWeight F p) / y ^ (1 - a))
      atTop (𝓝 0) := by
    have hl := (weight_below_of_moment hw (root_weight_nonneg F)).mul
      (isLittleO_log_rpow_atTop (sub_pos.mpr ha1)).tendsto_div_nhds_zero
    rw [mul_zero] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    exact div_mul_div_cancel₀ (log_pos hy).ne'
  have hsum := (band_limit_of_moment hw (root_weight_nonneg F) ha ha1).add hlow
  rw [add_zero] at hsum
  filter_upwards [hsum.eventually_lt_const hlog, eventually_gt_atTop (1 : ℝ)] with y hb hy
  have hy0 := zero_lt_one.trans hy
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  exact (roots_by_band F a hy).trans_lt hb

/-- Total root count through C X is o(X). -/
theorem sparse_roots_of_moment {F : Polynomial ℤ} {C : ℝ}
    (hw : FirstMoment (rootWeight F)) (hc : 0 < C) :
    Tendsto (fun X : ℝ => (∑ p ∈ primeThrough (C * X), (rho F p : ℝ)) / X)
      atTop (𝓝 0) := by
  refine through_zero (D := id) hc (fun p => Nat.cast_nonneg _) (eventually_ge_atTop 0) ?_
  have hc' : 0 < 2 * C := by positivity
  have hk : Tendsto (fun X : ℝ => 2 * C * X) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc').mpr tendsto_id
  have h := ((roots_below_of_moment hw).comp hk).const_mul (2 * C)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun X => ?_)
  simp only [Function.comp_apply, id_eq, ← mul_div_assoc, mul_div_mul_left _ _ hc'.ne']

end PrimeFactors
