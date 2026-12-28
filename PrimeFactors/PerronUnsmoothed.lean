import PrimeFactors.PerronSeries

/-! # Removing the linear weight from the Perron sum -/

noncomputable section
namespace PrimeFactors.Perron
open Filter Real Finset

/-- The slope of the linear smoothing between two points is bounded by
the ordinary partial sums at the endpoints. -/
theorem smoothed_slope (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, f n) * (y-x) ≤ smoothed f y - smoothed f x ∧
    smoothed f y - smoothed f x ≤ (∑ n ∈ Icc 1 ⌊y⌋₊, f n) * (y-x) := by
  have hsub : Icc 1 ⌊x⌋₊ ⊆ Icc 1 ⌊y⌋₊ := Icc_subset_Icc le_rfl (Nat.floor_mono hxy)
  unfold smoothed
  constructor
  · rw [le_sub_iff_add_le, sum_mul, ← sum_add_distrib]
    simp only [← mul_add, sub_add_sub_cancel]
    refine sum_le_sum_of_subset_of_nonneg hsub ?_
    intro n hn _
    exact mul_nonneg (hf n) (sub_nonneg.mpr
      ((Nat.le_floor_iff (hx.trans hxy)).mp (mem_Icc.mp hn).2))
  · rw [sub_le_comm, sum_mul, ← sum_sub_distrib]
    simp only [← mul_sub, sub_sub_sub_cancel_left]
    rw [← sum_sdiff hsub]
    refine add_le_of_nonpos_left (sum_nonpos ?_)
    intro n hn
    obtain ⟨hn,hx₁⟩ := mem_sdiff.mp hn
    exact mul_nonpos_of_nonneg_of_nonpos (hf n) (sub_nonpos.mpr (le_of_not_ge fun h =>
      hx₁ (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,Nat.le_floor h⟩)))

private theorem step_size {a x : ℝ} (hx : 1 ≤ x) (hal : (a/4)^2 ≤ log x)
    (he : exp (-(a/4) * √(log x)) ≤ 1/2) :
    1 ≤ x * exp (-(a/4) * √(log x)) ∧ x * exp (-(a/4) * √(log x)) ≤ x / 2 := by
  have hx₀ := zero_lt_one.trans_le hx
  have h := mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le hal) (sqrt_nonneg (log x))
  rw [← sq, sq_sqrt (log_nonneg hx)] at h
  refine ⟨?_, by linarith only [mul_le_mul_of_nonneg_left he hx₀.le]⟩
  conv_rhs => lhs; rw [← exp_log hx₀]
  rw [← exp_add, one_le_exp_iff]
  linarith

private theorem nearby_error {a C x y : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hx : 1 ≤ x) (hl : 2 * log 2 ≤ log x) (hlo : x / 2 ≤ y) (hhi : y ≤ 2*x) :
    C * y^2 * exp (-a * √(log y)) ≤ 4*C * (x * exp (-(a/4) * √(log x)))^2 := by
  have hx₀ := zero_lt_one.trans_le hx
  have hy := (half_pos hx₀).trans_le hlo
  have hlog := log_le_log (half_pos hx₀) hlo
  rw [log_div hx₀.ne' (by norm_num)] at hlog
  have hs : √(log x) / 2 ≤ √(log y) := by
    apply le_sqrt_of_sq_le
    nlinarith only [sq_sqrt (log_nonneg hx),hlog,hl,log_nonneg hx]
  have he : exp (-a * √(log y)) ≤ exp (-(a/4) * √(log x))^2 := by
    rw [sq, ← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hs ha.le]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hy.le hhi 2) hC.le) he (exp_pos _).le (by positivity)).trans_eq ?_
  ring

/-- Finite differences at x ± h remove the weight, taking
h = x exp(−(a/4) √(log x)). This choice absorbs the lower order term
coming from the centre of the quadratic (x − 1)² / 2. -/
theorem unsmooth_exp (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (h : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |smoothed f x - (x-1)^2/2| ≤ C * x^2 * exp (-a * sqrt (log x))) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) - x| ≤ C*x*exp (-a*sqrt (log x)) := by
  obtain ⟨a,C,ha,hC,h⟩ := h
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  have ha₄ : 0 < a/4 := by positivity
  have ht : Tendsto (fun x : ℝ => a/4 * sqrt (log x)) atTop atTop := by
    apply Tendsto.const_mul_atTop ha₄
    simp only [sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp tendsto_log_atTop
  have he := (tendsto_exp_neg_atTop_nhds_zero.comp ht).eventually_le_const
    (by norm_num : (0:ℝ) < 1/2)
  refine ⟨a/4, 2 + 8*C, ha₄, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*T),
    tendsto_log_atTop.eventually_ge_atTop ((a/4)^2),
    tendsto_log_atTop.eventually_ge_atTop (2*log 2),he] with x hx hxT hal hl he
  let u := x * exp (-(a/4) * √(log x))
  have hu : 1 ≤ u ∧ u ≤ x/2 := step_size hx hal (by simpa only [Function.comp_apply,neg_mul] using he)
  have hu₀ := zero_lt_one.trans_le hu.1
  have herr (y : ℝ) (hy : x/2 ≤ y) (hy' : y ≤ 2*x) :
      |smoothed f y - (y-1)^2/2| ≤ 4*C*u^2 :=
    (hT _ (by linarith only [hy,hxT])).trans (nearby_error ha hC hx hl hy hy')
  have hmid := abs_le.mp (herr x (by linarith) (by linarith))
  have hleft := abs_le.mp (herr (x-u) (by linarith [hu.2]) (by linarith))
  have hright := abs_le.mp (herr (x+u) (by linarith) (by linarith [hu.2]))
  have hup := (smoothed_slope f hf (x := x) (y := x+u) (by linarith) (by linarith)).1
  have hlo := (smoothed_slope f hf (x := x-u) (y := x) (by linarith [hu.2]) (by linarith)).2
  rw [mul_assoc]
  change |_ - x| ≤ (2 + 8*C)*u
  apply (mul_le_mul_iff_left₀ hu₀).mp
  rw [← abs_of_pos hu₀, ← abs_mul, abs_of_pos hu₀, abs_le]
  have huu := mul_le_mul_of_nonneg_right hu.1 hu₀.le
  constructor
  · linarith only [hlo,hmid.1,hleft.2,huu,sq_nonneg u]
  · linarith only [hup,hmid.1,hright.2,hu₀,sq_nonneg u]

end PrimeFactors.Perron
