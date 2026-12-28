import PrimeFactors.Construct

/-!
# Quantitative prime-root estimate and its weighted consequence

The estimate is proved in FordQianProof. Here we deduce the weighted
estimate by discrete partial summation on the integers.
-/

noncomputable section

namespace PrimeFactors

open Filter Topology Real Finset

/-- Quantitative prime-root estimate with a decaying remainder. -/
def FordQian (F : Polynomial ℤ) : Prop :=
  ∃ b c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ y : ℝ in atTop,
    |(∑ l ∈ primeThrough y, rootWeight F l) - log (log y) - b| ≤
      D * exp (-c * sqrt (log y))

private theorem fq_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun y : ℝ => c * sqrt (log y)) atTop atTop := by
  apply Tendsto.const_mul_atTop hc
  simp only [sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp tendsto_log_atTop

theorem root_estimate_of_fq {F : Polynomial ℤ} (h : FordQian F) : PrimeRootEstimate F := by
  obtain ⟨b, c, D, hc, _, h⟩ := h
  have ht : Tendsto (fun y : ℝ => D * exp (-c * sqrt (log y))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (tendsto_exp_neg_atTop_nhds_zero.comp (fq_scale hc)).const_mul D
  refine ⟨b, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [h, ht.eventually (gt_mem_nhds hε)] with y hy hεy
  rw [Real.dist_eq]
  exact hy.trans_lt hεy

private def fqSum (F : Polynomial ℤ) (n : ℕ) : ℝ :=
  ∑ p ∈ primeThrough n, rootWeight F p

private def fqWeighted (F : Polynomial ℤ) (n : ℕ) : ℝ :=
  ∑ p ∈ primeThrough n, rootWeight F p * log p

private theorem fq_decay {F : Polynomial ℤ} (h : FordQian F) :
    ∃ b : ℝ, ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ∧ 1 ≤ log n ∧
      |fqSum F n - log (log n) - b| * (log n)^2 ≤ 1 := by
  obtain ⟨b, c, D, hc, _, h⟩ := h
  have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp (fq_scale hc)).const_mul
    (D / c^4)
  rw [mul_zero] at ht
  have hev : ∀ᶠ y : ℝ in atTop, 0 < y ∧ 1 ≤ log y ∧
      |(∑ p ∈ primeThrough y, rootWeight F p) - log (log y) - b| * (log y)^2 ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 1),
      h, ht.eventually (ge_mem_nhds zero_lt_one)] with y hy hlog hF hsmall
    refine ⟨hy, hlog, (mul_le_mul_of_nonneg_right hF (sq_nonneg _)).trans ?_⟩
    change D / c^4 * ((c * √(log y))^4 * exp (-(c * √(log y)))) ≤ 1 at hsmall
    rw [mul_pow, show (√(log y)) ^ 4 = (log y)^2 by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt (zero_le_one.trans hlog)]] at hsmall
    rw [neg_mul]
    convert hsmall using 1
    field_simp
  exact ⟨b, tendsto_natCast_atTop_atTop.eventually hev⟩

private theorem fq_jump (F : Polynomial ℤ) (n : ℕ) :
    fqWeighted F (n+1) - fqWeighted F n =
      (fqSum F (n+1) - fqSum F n) * log ((n+1 : ℕ) : ℝ) := by
  simp only [fqWeighted, fqSum, primeThrough, Nat.floor_natCast, sum_filter,
    sum_range_succ, add_sub_cancel_left]
  split <;> simp

private theorem fq_log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  exact (mul_le_mul_of_nonneg_left h hx.le).trans (by rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one])

private theorem fq_log_step {n : ℕ} (hn : 0 < (n : ℝ)) :
    log n ≤ log ((n+1 : ℕ) : ℝ) ∧
      (log ((n+1 : ℕ) : ℝ) - log n) * log n ≤ 1 := by
  push_cast
  have hlog := log_le_log hn (show (n : ℝ) ≤ n + 1 by linarith)
  refine ⟨hlog, ?_⟩
  calc
    _ ≤ (log (n+1) - log n) * n := mul_le_mul_of_nonneg_left
      (by linarith [log_le_sub_one_of_pos hn]) (sub_nonneg.mpr hlog)
    _ ≤ 1 := by rw [mul_comm]; linarith [fq_log_le hn (show 0 < (n : ℝ) + 1 by linarith)]

/-- The error in one step of partial summation is dominated by a telescoping difference. -/
private theorem fq_step {x y e : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hstep : (y-x) * x ≤ 1) (he : |e| * x^2 ≤ 1) :
    |(y-x) * e - (y * (log y - log x) - (y-x))| ≤ 4 * (1/x - 1/y) := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hy' := hx'.trans_le hxy
  have hδ := sub_nonneg.mpr hxy
  have hmin : 0 ≤ y * (log y - log x) - (y-x) := by
    linarith [fq_log_le hy' hx']
  have hmax : (y * (log y - log x) - (y-x)) * x ≤ (y-x)^2 := by
    linarith [mul_le_mul_of_nonneg_left (fq_log_le hx' hy') hy'.le]
  have ha : (y * (log y - log x) - (y-x)) * x^2 ≤ y-x := by
    calc
      _ = ((y * (log y - log x) - (y-x)) * x) * x := by ring
      _ ≤ (y-x)^2 * x := mul_le_mul_of_nonneg_right hmax hx'.le
      _ = (y-x) * ((y-x)*x) := by ring
      _ ≤ y-x := mul_le_of_le_one_right hδ hstep
  have hb : |(y-x) * e| * x^2 ≤ y-x := by
    rw [abs_mul, abs_of_nonneg hδ, mul_assoc]
    exact mul_le_of_le_one_right hδ he
  have hy2 : y ≤ 2*x := by nlinarith [mul_le_mul_of_nonneg_left hx hδ]
  calc
    _ ≤ 2 * (y-x) / x^2 := by
      rw [le_div_iff₀ (by positivity)]
      apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (sq_nonneg x)).trans
      rw [abs_of_nonneg hmin, add_mul]
      linarith
    _ ≤ _ := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hy2 hδ]

/-- Subtract the term whose discrete derivative contains the unweighted error. -/
private def fqResidual (F : Polynomial ℤ) (b : ℝ) (n : ℕ) : ℝ :=
  (fqSum F n - log (log n) - b) * log n - (fqWeighted F n - log n)

private theorem fq_residual_step {F : Polynomial ℤ} {b : ℝ} {n : ℕ}
    (hn : 0 < (n : ℝ)) (hx : 1 ≤ log n)
    (he : |fqSum F n - log (log n) - b| * (log n)^2 ≤ 1) :
    |fqResidual F b (n+1) - fqResidual F b n| ≤
      4 * (1 / log n - 1 / log ((n+1 : ℕ) : ℝ)) := by
  obtain ⟨hxy, hstep⟩ := fq_log_step hn
  convert fq_step hx hxy hstep he using 2
  unfold fqResidual
  linear_combination -(fq_jump F n)

private theorem fq_weighted_nat {F : Polynomial ℤ} (h : FordQian F) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ∧ 1 ≤ log n ∧
      |fqWeighted F n - log n| ≤ A := by
  obtain ⟨b, hb⟩ := fq_decay h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  let A := |fqResidual F b N| + 4 * (1 / log N)
  have hA : 0 ≤ A := by
    have hlog : 0 < log N := zero_lt_one.trans_le (hN N le_rfl).2.1
    unfold A
    positivity
  have hbound (n : ℕ) (hn : N ≤ n) :
      |fqResidual F b n| + 4 * (1 / log n) ≤ A := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      obtain ⟨hn', hx, he⟩ := hN n hn
      have hs := fq_residual_step hn' hx he
      have htri := abs_sub_le (fqResidual F b (n+1)) (fqResidual F b n) 0
      rw [sub_zero, sub_zero] at htri
      linarith
  refine ⟨A+1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨hn', hx, he⟩ := hN n hn
  have hx' : 0 < log n := zero_lt_one.trans_le hx
  have hres : |fqResidual F b n| ≤ A :=
    (le_add_of_nonneg_right (by positivity)).trans (hbound n hn)
  have herr : |(fqSum F n - log (log n) - b) * log n| ≤ 1 := by
    rw [abs_mul, abs_of_pos hx']
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hx (by decide : 2 ≠ 0)) (abs_nonneg _)).trans he
  refine ⟨hn', hx, ?_⟩
  have htri := abs_sub_le (fqWeighted F n - log n)
    ((fqSum F n - log (log n) - b) * log n) 0
  rw [sub_zero, sub_zero, abs_sub_comm (fqWeighted F n - log n)] at htri
  exact htri.trans (add_le_add hres herr)

theorem weighted_of_fq {F : Polynomial ℤ} (h : FordQian F) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ y : ℝ in atTop,
      |(∑ l ∈ primeThrough y, rootWeight F l * log l) - log y| ≤ A := by
  obtain ⟨A, hA, hnat⟩ := fq_weighted_nat h
  refine ⟨A+1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), tendsto_nat_floor_atTop.eventually hnat] with y hy hfloor
  let n := ⌊y⌋₊
  obtain ⟨hn, hx, he⟩ := hfloor
  have hny : (n : ℝ) ≤ y := Nat.floor_le hy
  have hyn : y ≤ ((n+1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one y).le
  have hsum : (∑ l ∈ primeThrough y, rootWeight F l * log l) = fqWeighted F n := by
    simp only [fqWeighted, primeThrough, n, Nat.floor_natCast]
  rw [hsum]
  refine (abs_sub_le _ (log n) _).trans (add_le_add he ?_)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (log_le_log hn hny))]
  have hupper := log_le_log (hn.trans_le hny) hyn
  obtain ⟨hxy, hstep⟩ := fq_log_step hn
  exact (sub_le_sub_right hupper _).trans
    ((le_mul_of_one_le_right (sub_nonneg.mpr hxy) hx).trans hstep)

end PrimeFactors
