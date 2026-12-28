import PrimeFactors.ZFInput
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Schwarz

/-! Logarithmic derivative estimates on a zero-free disc. -/

noncomputable section
namespace PrimeFactors.ZF
open Metric Set Complex

variable {f : ℂ → ℂ} {c z : ℂ} {R A u : ℝ}

/-- The normalized logarithm has value zero at the centre. -/
theorem normalized_log (hR : 0 < R) (hd : DifferentiableOn ℂ f (ball c R))
    (hne : ∀ x ∈ ball c R, f x ≠ 0) :
    ∃ g : ℂ → ℂ, g c = 0 ∧
      (∀ x ∈ ball c R, HasDerivAt g (deriv f x / f x) x) ∧
      ∀ x ∈ ball c R, f x = f c * exp (g x) := by
  obtain ⟨G,hG⟩ := ((hd.deriv isOpen_ball).div hd hne).isExactOn_ball
  let g (x : ℂ) := G x - G c
  have hg (x : ℂ) (hx : x ∈ ball c R) : HasDerivAt g (deriv f x / f x) x :=
    (hG x hx).sub_const _
  have hc : g c = 0 := sub_self _
  refine ⟨g,hc,hg,?_⟩
  let v (x : ℂ) := f x / exp (g x)
  have hv (x : ℂ) (hx : x ∈ ball c R) : HasDerivAt v 0 x := by
    have h := (hd.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
    convert h.div (hg x hx).cexp (exp_ne_zero _) using 1
    field_simp [hne x hx]
    ring
  intro x hx
  have heq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
    (fun y hy => (hv y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hv y hy).deriv) hx (mem_ball_self hR)
  unfold v at heq
  rw [hc, exp_zero, div_one] at heq
  exact (div_eq_iff (exp_ne_zero _)).mp heq

private theorem cayley_lt {x : ℂ} (ha : 0 < A) (hx : x.re < A) :
    ‖x‖ < ‖((2*A : ℝ) : ℂ) - x‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
  nlinarith [mul_lt_mul_of_pos_left hx ha]

/-- Borel–Carathéodory in a form suited to taking a second derivative
estimate on an inner disc. -/
theorem real_to_norm (hd : DifferentiableOn ℂ f (ball c R)) (hc : f c = 0)
    (ha : 0 < A) (hbound : ∀ x ∈ ball c R, (f x).re < A)
    (hu : 0 < u) (hz : dist z c + u < R) :
    ‖f z‖ < 2 * A * R / u := by
  have hR : 0 < R := by linarith [dist_nonneg (x := z) (y := c)]
  have hz' : z ∈ ball c R := mem_ball.mpr (by linarith)
  let g (x : ℂ) := ((2*A : ℝ) : ℂ) - f x
  have hg (x : ℂ) (hx : x ∈ ball c R) : 0 < ‖g x‖ :=
    (norm_nonneg _).trans_lt (cayley_lt ha (hbound x hx))
  have hg' : DifferentiableOn ℂ (f / g) (ball c R) :=
    hd.div (differentiableOn_const _ |>.sub hd) (fun x hx => norm_pos_iff.mp (hg x hx))
  have hzero : (f / g) c = 0 := by simp [hc]
  have hmap : MapsTo (f / g) (ball c R) (ball ((f / g) c) 1) := by
    intro x hx
    rw [hzero, mem_ball, dist_zero_right, Pi.div_apply, norm_div, div_lt_one (hg x hx)]
    exact cayley_lt ha (hbound x hx)
  have h := dist_le_div_mul_dist_of_mapsTo_ball hg' hmap hz'
  rw [hzero, dist_zero_right, Pi.div_apply, norm_div, div_le_iff₀ (hg z hz')] at h
  have hh := mul_le_mul_of_nonneg_left h hR.le
  rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hR.ne', one_mul] at hh
  have ht : ‖g z‖ ≤ 2 * A + ‖f z‖ := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hp := hh.trans (mul_le_mul_of_nonneg_left ht dist_nonneg)
  rw [lt_div_iff₀ hu]
  nlinarith [mul_lt_mul_of_pos_right hz (show 0 < 2*A + ‖f z‖ by positivity)]

/-- The logarithmic derivative stays small in the interior of a
zero-free disc if growth relative to the centre is controlled. -/
theorem regular_bound (hd : DifferentiableOn ℂ f (ball c R))
    (hne : ∀ x ∈ ball c R, f x ≠ 0) (ha : 0 < A)
    (hbound : ∀ x ∈ ball c R, ‖f x‖ < ‖f c‖ * Real.exp A)
    (hu : 0 < u) (hz : dist z c + 2*u ≤ R) :
    ‖deriv f z / f z‖ ≤ 4 * A * R / u^2 := by
  have hR : 0 < R := by linarith [dist_nonneg (x := z) (y := c)]
  have hz' : z ∈ ball c R := mem_ball.mpr (by linarith)
  obtain ⟨g,hc,hg,he⟩ := normalized_log hR hd hne
  have hgd : DifferentiableOn ℂ g (ball c R) :=
    fun x hx => (hg x hx).differentiableAt.differentiableWithinAt
  have hre (x : ℂ) (hx : x ∈ ball c R) : (g x).re < A := by
    have h := hbound x hx
    rw [he x hx, norm_mul, norm_exp] at h
    exact Real.exp_lt_exp.mp (lt_of_mul_lt_mul_left h (norm_nonneg _))
  have hdist (x : ℂ) (hx : x ∈ ball z u) : dist x c + u < R := by
    linarith [mem_ball.mp hx, dist_triangle x z c]
  have hsub : ball z u ⊆ ball c R := fun x hx => mem_ball.mpr (by linarith [hdist x hx])
  have hmap : MapsTo g (ball z u) (ball (g z) (4 * A * R / u)) := by
    intro x hx
    rw [mem_ball, dist_eq_norm]
    refine (norm_sub_le _ _).trans_lt ?_
    have h₁ := real_to_norm hgd hc ha hre hu (hdist x hx)
    have h₂ := real_to_norm hgd hc ha hre hu (hdist z (mem_ball_self hu))
    exact (add_lt_add h₁ h₂).trans_eq (by ring)
  have h := norm_deriv_le_div_of_mapsTo_ball (hgd.mono hsub) hmap hu
  rw [(hg z hz').deriv] at h
  exact h.trans_eq (by ring)

end PrimeFactors.ZF
