import PrimeFactors.PerronKernel

noncomputable section
open Set MeasureTheory Complex
namespace PrimeFactors.Perron

def mainTerm (y : ℝ) : ℂ :=
  (1/2 : ℂ) • ((y : ℂ) ^ (-1 : ℂ) • ramp y - ramp y)

theorem has_main {z : ℂ} (hz : 1 < z.re) :
    HasMellin mainTerm z (kernel z * (1/(z-1))) := by
  have hz' : 0 < (z + -1).re := by simp; linarith
  have h := has_ramp hz'
  have h' := has_ramp (lt_trans zero_lt_one hz)
  have h₁ := hasMellin_sub (MellinConvergent.cpow_smul.mpr h.1) h'.1
  rw [mellin_cpow_smul,h.2,h'.2] at h₁
  have ha := hasMellin_const_smul h₁.1 (1/2 : ℂ)
  rw [h₁.2,smul_eq_mul] at ha
  refine ⟨ha.1,ha.2.trans ?_⟩
  have hne := (ker_ne hz').1
  rw [← sub_eq_add_neg] at hne
  obtain ⟨hn,hp⟩ := ker_ne (lt_trans zero_lt_one hz)
  rw [← sub_eq_add_neg,kernel,kernel,sub_add_cancel]
  field_simp
  ring

theorem main_int {σ : ℝ} (hs : 1 < σ) :
    VerticalIntegrable (fun z => kernel z * (1/(z-1))) σ := by
  have h₀ := kernel_int (σ := σ) (by linarith)
  have hb : ∀ t : ℝ, σ - 1 ≤ ‖line σ t - 1‖ := fun t => by
    simpa using re_le_norm (line σ t - 1)
  have ht : 0 < σ - 1 := by linarith
  have hc : Continuous (fun t : ℝ => 1 / (line σ t - 1)) :=
    continuous_const.div (by unfold line; fun_prop)
      fun t => norm_pos_iff.mp (ht.trans_le (hb t))
  apply (h₀.norm.mul_const (1 / (σ - 1))).mono'
    (h₀.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  filter_upwards with t
  change ‖kernel (line σ t) * (1/(line σ t-1))‖ ≤ ‖kernel (line σ t)‖ * _
  rw [norm_mul,norm_div,norm_one]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le ht (hb t)) (norm_nonneg _)

theorem main_value {σ x : ℝ} (hs : 1 < σ) (hx : 1 ≤ x) :
    (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, V x (line σ t) * (1 / (line σ t - 1))) =
      (((x - 1)^2 / (2*x) : ℝ) : ℂ) := by
  have h₀ := zero_lt_one.trans_le hx
  have hp := inv_pos.mpr h₀
  have hne := ofReal_ne_zero.mpr hp.ne'
  have hc : ContinuousAt mainTerm x⁻¹ := by
    have h := ramp_cont hp
    unfold mainTerm
    simp only [cpow_neg,cpow_one,smul_eq_mul]
    exact continuousAt_const.mul (((continuous_ofReal.continuousAt.inv₀ hne).mul h).sub h)
  simp_rw [V,mul_assoc]
  refine (invert h₀ (g := fun z => kernel z * (1/(z-1)))
    (fun z hz => has_main (by rwa [hz])) (main_int hs) hc).trans ?_
  rw [mainTerm,ramp_eq hp,max_eq_left (sub_nonneg.mpr (inv_le_one_of_one_le₀ hx)),
    cpow_neg,cpow_one,smul_eq_mul,smul_eq_mul]
  have hn := ofReal_ne_zero.mpr h₀.ne'
  push_cast
  rw [inv_inv]
  field_simp

end PrimeFactors.Perron
