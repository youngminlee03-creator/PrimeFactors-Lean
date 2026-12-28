import PrimeFactors.PerronIntegral
import PrimeFactors.PerronRect

/-! Shift the integral of G = H'/H. The logarithmic bound in the
zero-free rectangle is weakened to C T to simplify the optimization. -/
noncomputable section
open Set MeasureTheory Complex
namespace PrimeFactors.Perron

theorem shift {x T l σ C D : ℝ} (hx : 1 ≤ x) (ht : 0 < T)
    (hl : 1/2 ≤ l) (hl' : l ≤ 1) (hs : 1 < σ) (hs' : σ ≤ 2)
    (hC : 0 < C) (hD : 0 < D) (G : ℂ → ℂ)
    (hbox : ∀ z : ℂ, l ≤ z.re → z.re ≤ σ → |z.im| ≤ T →
      DifferentiableAt ℂ G z ∧ ‖G z‖ ≤ C*T)
    (hdr : ∀ t : ℝ, DifferentiableAt ℂ G (line σ t))
    (hbr : ∀ t : ℝ, ‖G (line σ t)‖ ≤ D/(σ-1)) :
    ‖∫ t : ℝ, integrand G x (line σ t)‖ ≤
      (24*C+8*D) * (T^2 * x^l + x^σ / ((σ-1)*T)) := by
  have hx0 := zero_lt_one.trans_le hx
  have hs0 := sub_pos.mpr hs
  have hls := hl'.trans hs.le
  have hi := integrand_int hx0 hs hdr hbr
  have htail (t : ℝ) (ht' : T < |t|) :
      ‖integrand G x (line σ t)‖ ≤ (4 * (D/(σ-1)) * x^σ) / t^2 := by
    have h := integrand_norm (G := G) hx0 (by rw [line_re]; linarith) (hbr t)
    rw [line_re,line_im] at h
    have hpos : 0 < t^2 := sq_pos_of_ne_zero (abs_pos.mp (ht.trans ht'))
    exact h.trans (div_le_div_of_nonneg_left (by positivity) hpos (by linarith))
  have hleft (t : ℝ) (ht' : |t| ≤ T) :
      ‖integrand G x (line l t)‖ ≤ 4 * (C*T) * x^l := by
    have hh := (hbox (line l t) (by simp) (by simpa) (by simpa)).2
    have h := integrand_norm (G := G) hx0 (by rwa [line_re]) hh
    rw [line_re,line_im] at h
    exact h.trans (div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg t)))
  have htop (u t : ℝ) (hu : l ≤ u) (hu' : u ≤ σ) (ht' : |t| = T) :
      ‖integrand G x (line u t)‖ ≤ 4*C*x^σ/T := by
    have hh := (hbox (line u t) (by simpa) (by simpa) (by simpa using ht'.le)).2
    have h := integrand_norm (G := G) hx0 (by rw [line_re]; exact hl.trans hu) hh
    rw [line_re,line_im,← sq_abs t,ht'] at h
    refine h.trans ?_
    calc
      _ ≤ 4 * (C*T) * x^σ / T^2 := by
        refine le_trans (div_le_div_of_nonneg_left (by positivity)
          (by positivity : 0 < T^2) (by linarith : T^2 ≤ 1 + T^2)) ?_
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hu') (by positivity))
          (by positivity)
      _ = _ := by field_simp
  have hd (z : ℂ) (hz : l ≤ z.re) (hz' : z.re ≤ σ) (him : |z.im| ≤ T) :=
    integrand_diff hx0 (show 0 < z.re by linarith) (hbox z hz hz' him).1
  refine (trunc ht _ hi htail).trans ((add_le_add
    (rect (by linarith) hls hs' ht _ hd hleft htop) le_rfl).trans ?_)
  have hσ : x^σ/T ≤ x^σ/((σ-1)*T) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_of_le_one_left ht.le (by linarith))
  calc
    _ = 8*C*(T^2*x^l) + 16*C*(x^σ/T) + 8*D*(x^σ/((σ-1)*T)) := by
      field_simp
      ring
    _ ≤ 8*C*(T^2*x^l) + 16*C*(x^σ/((σ-1)*T)) + 8*D*(x^σ/((σ-1)*T)) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hσ (by positivity))) le_rfl
    _ ≤ _ := by
      have h₁ : 0 ≤ C*(T^2*x^l) := by positivity
      have h₂ : 0 ≤ D*(T^2*x^l) := by positivity
      have h₃ : 0 ≤ C*(x^σ/((σ-1)*T)) := by positivity
      linear_combination 16 * h₁ + 8 * h₂ + 8 * h₃

end PrimeFactors.Perron
