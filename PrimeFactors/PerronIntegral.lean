import PrimeFactors.PerronSeries

noncomputable section
open Set MeasureTheory Complex
namespace PrimeFactors.Perron

/-! Evaluate the integral of the regularized logarithmic derivative.
Subtracting the pole before shifting removes the need for a residue
calculation on the boundary of the rectangle. -/

def integrand (G : ℂ → ℂ) (x : ℝ) (z : ℂ) := V x z * G z

theorem integrand_diff {G : ℂ → ℂ} {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : 0 < z.re)
    (hg : DifferentiableAt ℂ G z) : DifferentiableAt ℂ (integrand G x) z := by
  obtain ⟨h₀,h₁⟩ := ker_ne hz
  have hn : ((x⁻¹ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (inv_pos.mpr hx).ne'
  have hd : DifferentiableAt ℂ (fun w : ℂ => ((x⁻¹ : ℝ) : ℂ) ^ (-w)) z :=
    differentiableAt_id.neg.const_cpow (Or.inl hn)
  unfold integrand V kernel
  exact (hd.mul (differentiableAt_const (1 : ℂ) |>.div
    (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (mul_ne_zero h₀ h₁))).mul hg

theorem integrand_norm {G : ℂ → ℂ} {x D : ℝ} (hx : 0 < x) {z : ℂ} (hz : 1/2 ≤ z.re)
    (hg : ‖G z‖ ≤ D) :
    ‖integrand G x z‖ ≤ 4 * D * x^z.re / (1 + z.im^2) := by
  rw [integrand,norm_mul,V_norm hx]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (ker_bound hz) (by positivity)) hg
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem integrand_int {G : ℂ → ℂ} {x σ D : ℝ} (hx : 0 < x) (hs : 1 < σ)
    (hd : ∀ t : ℝ, DifferentiableAt ℂ G (line σ t))
    (hb : ∀ t : ℝ, ‖G (line σ t)‖ ≤ D) :
    Integrable (fun t : ℝ => integrand G x (line σ t)) := by
  have hc : Continuous (fun t : ℝ => integrand G x (line σ t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (integrand_diff hx (by rw [line_re]; linarith) (hd t)).continuousAt.comp
        (show ContinuousAt (line σ) t by unfold line; fun_prop)
  apply (integrable_inv_one_add_sq.const_mul (4 * D * x^σ)).mono' hc.aestronglyMeasurable
  filter_upwards with t
  simpa only [line_re,line_im,div_eq_mul_inv] using
    integrand_norm (G := G) hx (by rw [line_re]; linarith) (hb t)

theorem smooth_identity {f : ℕ → ℝ} {G : ℂ → ℂ} {x σ : ℝ} (hx : 1 ≤ x) (hs : 1 < σ)
    (hi : Integrable (fun t : ℝ => integrand G x (line σ t)))
    (hf : LSeriesSummable (coeff f) σ)
    (he : ∀ z : ℂ, 1 < z.re → 1/(z-1) - G z = LSeries (coeff f) z) :
    |smoothed f x - (x-1)^2/2| ≤ x * ‖∫ t : ℝ, integrand G x (line σ t)‖ := by
  have hx' := zero_lt_one.trans_le hx
  have h₁ := main_value hs hx
  have h₂ := series_formula hs hx f hf
  have h₃ : Integrable (fun t : ℝ => V x (line σ t) * (1/(line σ t - 1))) := by
    simp_rw [V,mul_assoc]
    exact mul_int hx' (main_int hs)
  have hval (t : ℝ) : V x (line σ t) * LSeries (coeff f) (line σ t) =
      V x (line σ t) * (1/(line σ t - 1)) - integrand G x (line σ t) := by
    rw [← he _ (by simpa), mul_sub,integrand]
  simp_rw [hval] at h₂
  rw [integral_sub h₃ hi,smul_sub,h₁] at h₂
  have hb := congrArg (fun v : ℂ => ‖(((x-1)^2/(2*x) : ℝ) : ℂ) - v‖) h₂
  dsimp only at hb
  rw [sub_sub_cancel] at hb
  rw [norm_smul, Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi)),
    ← ofReal_sub, norm_real, Real.norm_eq_abs] at hb
  have haux : (x-1)^2 / (2*x) - smoothed f x / x =
      -(smoothed f x - (x-1)^2/2) / x := by field_simp; ring
  rw [haux,abs_div,abs_neg,abs_of_pos hx'] at hb
  rw [mul_comm x,← div_le_iff₀ hx',← hb]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((div_le_one (by positivity : 0 < 2 * Real.pi)).mpr (by linarith [Real.one_le_pi_div_two]))

end PrimeFactors.Perron
