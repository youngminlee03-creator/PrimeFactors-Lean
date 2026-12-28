import PrimeFactors.Transfer

/-!
# Normalized discrepancy after summing rectangles

The smoothing argument yields a power saving δ/2 on the summed remainder.
Since the local mass tends to a positive constant, this whole remainder
is eventually smaller than one additional copy of the relative error.
This recovers the normalized two-term inequality, without strengthening
the separate estimates for individual rectangles.
-/

noncomputable section
namespace PrimeFactors
open Filter Topology Real

theorem meanCoeff_pos {d : ℕ} (hd : 2 ≤ d) : 0 < meanCoeff d := by
  rw [(div_eq_iff (cap_pos d).ne').mp (meanCoeff_eq hd)]
  exact mul_pos (mul_pos (by norm_num) (tau_pos hd)) (cap_pos d)

/-- Absorb the sum of the errors from smoothing into the relative error. -/
theorem relative_error_of_mass {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hroot : Tendsto (localMass F d) atTop (𝓝 (meanCoeff d)))
    (hf : FourierInput F d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      |normalizedCount F d X - localMass F d X| ≤ C * localMass F d X / log X := by
  obtain ⟨A,hA,hN⟩ := discrepancy_of_fourier hd hdeg hf
  have hlim : Tendsto (fun X : ℝ => log X ^ 6 / X ^ (delta d / 2)) atTop (𝓝 0) := by
    simpa only [rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ)
        (half_pos (delta_pos d))).tendsto_div_nhds_zero
  have hsmall := hlim.const_mul (A ^ 2)
  rw [mul_zero] at hsmall
  have hcompare := hsmall.eventually_lt hroot (meanCoeff_pos hd)
  refine ⟨A + 1, by positivity, ?_⟩
  filter_upwards [hN, hcompare, eventually_gt_atTop (1 : ℝ)] with X hX hc hx
  rw [add_mul, one_mul, add_div]
  refine hX.trans (add_le_add le_rfl ?_)
  rw [le_div_iff₀ (log_pos hx), show 6 * (delta d / 12) = delta d / 2 by ring]
  refine le_trans (le_of_eq ?_) hc.le
  ring

/-- Original normalized bound in §4, with the same local mass and δ. -/
theorem rectangleError_of_mass {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hroot : Tendsto (localMass F d) atTop (𝓝 (meanCoeff d)))
    (hf : FourierInput F d) : RectangleError F d := by
  obtain ⟨C,hC,hrel⟩ := relative_error_of_mass hd hdeg hroot hf
  refine ⟨C,hC,?_⟩
  filter_upwards [hrel, eventually_gt_atTop (1 : ℝ)] with X hX hx
  have hpos := zero_lt_one.trans hx
  have hl := log_pos hx
  exact hX.trans (le_add_of_nonneg_right (by positivity))

theorem rectangleError_of_fourier {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hroot : RootMean (rootWeight F))
    (hf : FourierInput F d) : RectangleError F d :=
  rectangleError_of_mass hd hdeg (localMass_limit hd hroot) hf

end PrimeFactors
