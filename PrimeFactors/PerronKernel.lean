import Mathlib.Analysis.MellinInversion
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set MeasureTheory Complex
namespace PrimeFactors.Perron

def line (σ t : ℝ) : ℂ := σ + t * I

@[simp] theorem line_re (σ t : ℝ) : (line σ t).re = σ := by simp [line]
@[simp] theorem line_im (σ t : ℝ) : (line σ t).im = t := by simp [line]

def kernel (s : ℂ) := 1 / (s * (s+1))
def V (x : ℝ) (s : ℂ) := ((x⁻¹ : ℝ) : ℂ) ^ (-s) * kernel s
def ramp (y : ℝ) : ℂ := (Ioc (0 : ℝ) 1).indicator (fun _ => (1:ℂ)) y -
  (Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ)^ (1:ℂ)) y

theorem ker_bound {z : ℂ} (hz : 1/2 ≤ z.re) : ‖kernel z‖ ≤ 4 * (1 + z.im^2)⁻¹ := by
  have ha : 0 < z.re := by linarith
  have hb : (1 + z.im^2)/4 ≤ ‖z‖*‖z+1‖ := by
    have hle : ‖z‖ ≤ ‖z+1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        normSq_apply,normSq_apply,add_re,add_im,one_re,one_im]
      nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (norm_nonneg _))
    rw [← sq,Complex.sq_norm,normSq_apply]
    nlinarith [sq_nonneg z.im]
  rw [kernel,norm_div,norm_one,norm_mul]
  exact (one_div_le_one_div_of_le (by positivity) hb).trans_eq (by rw [one_div,inv_div,div_eq_mul_inv])

theorem V_norm {x : ℝ} (hx : 0 < x) (z : ℂ) : ‖V x z‖ = x ^ z.re * ‖kernel z‖ := by
  rw [V,norm_mul,norm_cpow_eq_rpow_re_of_pos (inv_pos.mpr hx),neg_re,
    Real.inv_rpow hx.le,Real.rpow_neg hx.le,inv_inv]

theorem ker_ne {z : ℂ} (hz : 0 < z.re) : z ≠ 0 ∧ z+1 ≠ 0 := by
  have h : 0 < (z+1).re := by simpa using (show 0 < z.re + 1 by linarith)
  exact ⟨fun he => by simp [he] at hz, fun he => by simp [he] at h⟩

theorem kernel_int {σ : ℝ} (hs : 1/2 ≤ σ) : VerticalIntegrable kernel σ := by
  have h : Continuous (fun t : ℝ => kernel (line σ t)) := by
    unfold kernel
    refine continuous_const.div (by unfold line; fun_prop) ?_
    intro t
    obtain ⟨h₁,h₂⟩ := ker_ne (z := line σ t) (by rw [line_re]; linarith)
    exact mul_ne_zero h₁ h₂
  apply (integrable_inv_one_add_sq.const_mul 4).mono' h.aestronglyMeasurable
  filter_upwards with t
  simpa only [line_im] using ker_bound (z := line σ t) (by rw [line_re]; exact hs)

theorem has_ramp {z : ℂ} (hz : 0 < z.re) : HasMellin ramp z (kernel z) := by
  obtain ⟨h₁,h₂⟩ := ker_ne hz
  have h := hasMellin_one_Ioc hz
  have h' := hasMellin_cpow_Ioc 1 (s := z) (by simp; linarith)
  have ha := hasMellin_sub h.1 h'.1
  rw [h.2,h'.2, show 1 / z - 1 / (z + 1) = kernel z by unfold kernel; field_simp; ring] at ha
  exact ha

theorem ramp_eq {y : ℝ} (hy : 0 < y) : ramp y = ((max (1-y) 0 : ℝ) : ℂ) := by
  by_cases h : y ≤ 1
  · simp [ramp,hy,h]
  · simp [ramp,h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

theorem ramp_cont {y : ℝ} (hy : 0 < y) : ContinuousAt ramp y := by
  refine (show ContinuousAt (fun t : ℝ => ((max (1-t) 0 : ℝ) : ℂ)) y by fun_prop).congr ?_
  filter_upwards [lt_mem_nhds hy] with t ht using (ramp_eq ht).symm

theorem invert {f : ℝ → ℂ} {g : ℂ → ℂ} {σ x : ℝ}
    (hx : 0 < x) (h : ∀ z : ℂ, z.re = σ → HasMellin f z (g z))
    (hg : VerticalIntegrable g σ) (hf : ContinuousAt f x⁻¹) :
    (1 / (2 * Real.pi) : ℝ) •
      (∫ t : ℝ, ((x⁻¹ : ℝ) : ℂ) ^ (-line σ t) * g (line σ t)) = f x⁻¹ := by
  have he (t : ℝ) : mellin f (line σ t) = g (line σ t) := (h _ (line_re _ _)).2
  have hi : VerticalIntegrable (mellin f) σ := by
    change Integrable (fun t : ℝ => mellin f (line σ t))
    simp_rw [he]
    exact hg
  simp_rw [← he]
  exact mellin_inversion σ f (inv_pos.mpr hx) (h σ (by simp)).1 hi hf

theorem invert_ramp {σ x : ℝ} (hs : 1/2 ≤ σ) (hx : 0 < x) :
    (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, V x (line σ t)) = ramp x⁻¹ :=
  invert hx (fun _ hz => has_ramp (by rw [hz]; linarith)) (kernel_int hs)
    (ramp_cont (inv_pos.mpr hx))

end PrimeFactors.Perron
