import PrimeFactors.PerronShift
import PrimeFactors.PerronRight
import PrimeFactors.PerronParameters
import PrimeFactors.PerronUnsmoothed

/-! A quantitative Tauberian theorem for a nonnegative Dirichlet series
given by the negative logarithmic derivative of a zeta function. -/
noncomputable section
namespace PrimeFactors.Perron
open Filter Real Topology

theorem quantitative_pnt {H : ℂ → ℂ} {a : ℝ} (h : ZFInput H a)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hs : ∀ z : ℂ, 1 < z.re → LSeriesSummable (coeff f) z)
    (he : ∀ z : ℂ, 1 < z.re → zfLog H z = LSeries (coeff f) z) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) - x| ≤ C * x * exp (-a * sqrt (log x)) := by
  obtain ⟨b,C,hb,hC,hzero⟩ := zero_free h
  obtain ⟨D,hD,hmajor⟩ := right_majorant h f hf hs he
  have hl : Tendsto (fun T : ℝ => b / log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have hp : Tendsto (fun T : ℝ => (log T)^2 / T) atTop (𝓝 0) := by
    simpa only [rpow_natCast, rpow_one] using
      (isLittleO_log_rpow_rpow_atTop ((2 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  apply unsmooth_exp f hf
  refine choose_parameters f hb (show 0 < 24*C+8*D by positivity) ?_
  filter_upwards [hzero,eventually_gt_atTop (1:ℝ),hl.eventually_lt_const h.ha,
    hl.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
    hp.eventually_lt_const zero_lt_one] with T hz ht ha hsmall htp
  intro x hx σ hσ hσ'
  let G := fun z : ℂ => deriv H z / H z
  let l := 1 - b / log T
  have h₀ := zero_lt_one.trans ht
  have h₁ := log_pos ht
  have hl₁ : 1/2 ≤ l := by unfold l; linarith
  have hl₂ : l ≤ 1 := sub_le_self _ (by positivity)
  have hpow : (log T)^2 ≤ T := (div_lt_one h₀).mp htp |>.le
  have hbox (z : ℂ) (hzl : l ≤ z.re) (hzr : z.re ≤ σ) (hzi : |z.im| ≤ T) :
      DifferentiableAt ℂ G z ∧ ‖G z‖ ≤ C*T := by
    obtain ⟨hne,hbnd⟩ := hz z hzl (hzr.trans hσ') hzi
    exact ⟨reg_diff h (by unfold l at hzl; linarith) hne,
      hbnd.trans (mul_le_mul_of_nonneg_left hpow hC.le)⟩
  have hdr (t : ℝ) : DifferentiableAt ℂ G (line σ t) :=
    reg_diff h (by rw [line_re]; linarith [h.ha]) (h.right _ (by simpa))
  have hbr := hmajor σ hσ hσ'
  have hi := integrand_int (zero_lt_one.trans_le hx) hσ hdr hbr
  refine (smooth_identity (f := f) hx hσ hi (hs _ (by simpa)) he).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (shift hx h₀ hl₁ hl₂ hσ hσ' hC hD G hbox hdr hbr) (zero_le_one.trans hx)).trans_eq ?_
  rw [← mul_assoc,mul_comm x]

end PrimeFactors.Perron
