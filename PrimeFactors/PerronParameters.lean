import PrimeFactors.PerronSeries

/-!
# Optimizing the height in the contour shift

Put a = √(b/10) and T = exp(2a √log x). The shifted vertical integral
has exactly the factor exp(−a √log x). At σ = 1 + 1/log x the extra
factor log x in the truncation error is absorbed by the remaining decay.
-/

noncomputable section
namespace PrimeFactors.Perron
open Real Filter Topology

private theorem sqrt_scale {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => a * √(log x)) atTop atTop := by
  apply Tendsto.const_mul_atTop ha
  simp only [sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp tendsto_log_atTop

private theorem truncation_decay {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, log x * exp (-a * √(log x)) ≤ 1 := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (sqrt_scale ha)
  filter_upwards [h.eventually (ge_mem_nhds (show 0 < a^2 by positivity)),
    eventually_ge_atTop (1 : ℝ)] with x h₁ hx
  change (a * √(log x))^2 * exp (-(a * √(log x))) ≤ a^2 at h₁
  rw [mul_pow, sq_sqrt (log_nonneg hx), mul_assoc] at h₁
  rw [neg_mul]
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < a^2)).mp (by rwa [mul_one])

private theorem shift_term {a b x : ℝ} (ha : 0 < a) (hab : b = 10 * a^2)
    (hx : 0 < x) (hl : 0 < log x) :
    exp (2*a*√(log x)) ^ 2 * x ^ (1 - b / log (exp (2*a*√(log x)))) =
      x * exp (-a * √(log x)) := by
  have hy := sqrt_pos.mpr hl
  have he : log x * (b / (2*a*√(log x))) = 5*a*√(log x) := by
    rw [hab]
    field_simp
    rw [sq_sqrt hl.le]
    ring
  rw [log_exp, rpow_def_of_pos hx, sq, ← exp_add, ← exp_add, mul_sub, he,
    show 2*a*√(log x) + 2*a*√(log x) + (log x * 1 - 5*a*√(log x)) =
      log x + -a * √(log x) by ring, exp_add, exp_log hx]

private theorem truncation_term {a x : ℝ} (hx : 0 < x) (hl : 0 < log x)
    (hsmall : log x * exp (-a * √(log x)) ≤ 1) :
    x ^ (1 + 1 / log x) / (((1 + 1 / log x) - 1) * exp (2*a*√(log x))) ≤
      exp 1 * x * exp (-a * √(log x)) := by
  have he : x ^ (1 + 1 / log x) = x * exp 1 := by
    rw [rpow_add hx, rpow_one, rpow_def_of_pos hx, mul_div_cancel₀ _ hl.ne']
  have ht : exp (2*a*√(log x)) = (exp (-a * √(log x)) ^ 2)⁻¹ := by
    rw [sq, ← exp_add, ← exp_neg]
    congr 1
    ring
  rw [he, add_sub_cancel_left, ht]
  refine le_trans ?_ (mul_le_of_le_one_right
    (by positivity : 0 ≤ exp 1 * x * exp (-a * √(log x))) hsmall)
  exact le_of_eq (by field_simp)

theorem choose_parameters (f : ℕ → ℝ) {b K : ℝ} (hb : 0 < b) (hK : 0 < K)
    (h : ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, 1 ≤ x → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      |smoothed f x - (x-1)^2/2| ≤
        K*x*(T^2 * x^(1-b/log T) + x^σ / ((σ-1)*T))) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |smoothed f x - (x-1)^2/2| ≤ C * x^2 * exp (-a * √(log x)) := by
  let a := √(b/10)
  have ha : 0 < a := by unfold a; positivity
  have hab : b = 10 * a^2 := by unfold a; rw [sq_sqrt (by positivity)]; ring
  have ht := tendsto_exp_atTop.comp (sqrt_scale (show 0 < 2 * a by positivity))
  refine ⟨a, K*(1+exp 1), ha, by positivity, ?_⟩
  filter_upwards [ht.eventually h, eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1, truncation_decay ha] with x h₁ hx hl hs
  have hx' := zero_lt_one.trans_le hx
  have hl' := zero_lt_one.trans_le hl
  have hσ : 1 + 1 / log x ≤ 2 := by linarith [one_div_le_one_div_of_le zero_lt_one hl]
  have h₂ := h₁ x hx (1 + 1 / log x) (lt_add_of_pos_right _ (by positivity)) hσ
  simp only [Function.comp_apply, shift_term ha hab hx' hl'] at h₂
  refine h₂.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (truncation_term hx' hl' hs)) (by positivity)).trans_eq ?_)
  ring

end PrimeFactors.Perron
