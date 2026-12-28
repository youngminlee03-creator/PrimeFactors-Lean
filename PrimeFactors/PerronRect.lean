import PrimeFactors.PerronKernel
/-! Bounds for the finite contour shift and the two discarded tails in
the smoothed Perron integral. -/

noncomputable section
open Set MeasureTheory Complex
namespace PrimeFactors.Perron

/-- Move the truncated vertical integral to the left edge of the rectangle.
The horizontal edges have length at most two each. -/
theorem rect {l σ T A B : ℝ} (hl : 0 ≤ l) (hs : l ≤ σ) (hσ : σ ≤ 2) (hT : 0 < T)
    (g : ℂ → ℂ)
    (hd : ∀ z : ℂ, l ≤ z.re → z.re ≤ σ → |z.im| ≤ T → DifferentiableAt ℂ g z)
    (ha : ∀ t : ℝ, |t| ≤ T → ‖g (line l t)‖ ≤ A)
    (hb : ∀ u t : ℝ, l ≤ u → u ≤ σ → |t| = T → ‖g (line u t)‖ ≤ B) :
    ‖∫ t : ℝ in -T..T, g (line σ t)‖ ≤ 2*T*A + 4*B := by
  have hT' : -T ≤ T := by linarith
  have hz : DifferentiableOn ℂ g
      (uIcc (line l (-T)).re (line σ T).re ×ℂ uIcc (line l (-T)).im (line σ T).im) := by
    intro z h
    rw [line_re, line_re, line_im, line_im, uIcc_of_le hs, uIcc_of_le hT', mem_reProdIm] at h
    exact (hd z h.1.1 h.1.2 (abs_le.mpr h.2)).differentiableWithinAt
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn g (line l (-T)) (line σ T) hz
  rw [line_re, line_re, line_im, line_im, sub_eq_zero] at hrect
  let V := fun u : ℝ => ∫ t : ℝ in -T..T, g (line u t)
  let H := fun t : ℝ => ∫ u : ℝ in l..σ, g (line u t)
  change H (-T) - H T + I • V σ = I • V l at hrect
  have hv : ‖V l‖ ≤ 2*T*A := by
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := A) ?_) ?_
    · intro t ht
      rw [uIoc_of_le hT'] at ht
      exact ha t (abs_le.mpr ⟨ht.1.le, ht.2⟩)
    · rw [abs_of_nonneg (sub_nonneg.mpr hT')]
      exact le_of_eq (by ring)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb l T le_rfl hs (abs_of_pos hT))
  have hh (t : ℝ) (ht : |t| = T) : ‖H t‖ ≤ 2*B := by
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_) ?_
    · intro u hu
      rw [uIoc_of_le hs] at hu
      exact hb u t hu.1.le hu.2 ht
    · rw [abs_of_nonneg (sub_nonneg.mpr hs), mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) hB
  calc
    _ = ‖I • V σ‖ := by rw [norm_smul, norm_I, one_mul]
    _ = ‖I • V l - (H (-T) - H T)‖ := by rw [← hrect, add_sub_cancel_left]
    _ ≤ ‖I • V l‖ + (‖H (-T)‖ + ‖H T‖) :=
      (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ _ := by
      rw [norm_smul, norm_I, one_mul]
      linarith [hh T (abs_of_pos hT), hh (-T) (by rw [abs_neg, abs_of_pos hT])]

private theorem tail_integral {T A : ℝ} (hT : 0 < T) (g : ℝ → ℂ)
    (ha : ∀ t : ℝ, T < t → ‖g t‖ ≤ A / t^2) :
    ‖∫ t : ℝ in Ioi T, g t‖ ≤ A / T := by
  have he : (-2 : ℝ) < -1 := by norm_num
  have hg : Integrable (fun t : ℝ => A * t ^ (-2 : ℝ)) (volume.restrict (Ioi T)) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt he hT) _
  refine le_trans (norm_integral_le_of_norm_le hg ?_) ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := T))] with t ht
    rw [Real.rpow_neg (hT.trans (show T < t from ht)).le, Real.rpow_two, ← div_eq_mul_inv]
    exact ha t ht
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt he hT,
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg hT.le, Real.rpow_one]
    exact le_of_eq (by ring)

/-- The omitted parts of the integral each cost at most A/T. -/
theorem trunc {T A : ℝ} (hT : 0 < T) (g : ℝ → ℂ) (hi : Integrable g)
    (ha : ∀ t : ℝ, T < |t| → ‖g t‖ ≤ A / t^2) :
    ‖∫ t : ℝ, g t‖ ≤ ‖∫ t : ℝ in -T..T, g t‖ + 2*A/T := by
  have hp := tail_integral (A := A) hT g (fun t ht => ha t (ht.trans_le (le_abs_self t)))
  have hn := tail_integral (A := A) hT (fun t => g (-t)) (by
    intro t ht
    simpa only [abs_neg, neg_sq] using ha (-t) (by rw [abs_neg]; exact ht.trans_le (le_abs_self _)))
  rw [integral_comp_neg_Ioi] at hn
  have hi₁ : IntegrableOn g (Iic T) := hi.integrableOn
  have hi₂ : IntegrableOn g (Iic (-T)) := hi.integrableOn
  have he := intervalIntegral.integral_Iic_sub_Iic hi₂ hi₁
  rw [← intervalIntegral.integral_Iic_add_Ioi hi₁ hi.integrableOn, sub_eq_iff_eq_add.mp he]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) hp).trans ?_
  exact (add_le_add (add_le_add le_rfl hn) le_rfl).trans_eq (by ring)

end PrimeFactors.Perron
