import PrimeFactors.PointwiseProof

/-!
# The coefficient 7 in the last line of §4

The normalized pair count contributes 8τ and the small-prime estimate
contributes −τ. Retaining both limits gives the lower limit for the
actual count of integers in (X, 2X] as X ranges over the reals.
-/

noncomputable section
namespace PrimeFactors
open Filter Topology Finset

variable {F : Polynomial ℤ} {d : ℕ}

theorem seven_lower_function (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    ∃ u : ℝ → ℝ, Tendsto u atTop (𝓝 (7 * tau d)) ∧
      ∀ᶠ X : ℝ in atTop, u X ≤ ((goodSet F d X).card : ℝ) / X :=
  seven_lower_of_means hd hdeg (proposition21_pointwise hd hdeg hirr)
    (indicator_error hd hdeg hirr)

theorem main_seven (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop,
      (7 * tau d - η) * X ≤ ((goodSet F d X).card : ℝ) := by
  obtain ⟨u,hu,h⟩ := seven_lower_function hd hdeg hirr
  intro η hη
  filter_upwards [hu.eventually_const_lt (sub_lt_self _ hη), h,
    eventually_gt_atTop (0 : ℝ)] with X hlow hX hx
  exact (le_div_iff₀ hx).mp (hlow.le.trans hX)

theorem main_seven_liminf (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    7 * tau d ≤ liminf (fun X : ℝ => ((goodSet F d X).card : ℝ) / X) atTop := by
  obtain ⟨u,hu,h⟩ := seven_lower_function hd hdeg hirr
  classical
  have hupper : ∀ᶠ X : ℝ in atTop, ((goodSet F d X).card : ℝ) / X ≤ 2 := by
    filter_upwards [window_limit.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
      eventually_gt_atTop (0 : ℝ)] with X hX hx
    exact (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (show (goodSet F d X).card ≤ (window X).card from card_filter_le _ _))
      hx.le).trans hX.le
  exact hu.liminf_eq.ge.trans (liminf_le_liminf h hu.isBoundedUnder_ge
    (isBoundedUnder_of_eventually_le hupper).isCoboundedUnder_ge)

/-- Theorem 1.1 with both the pointwise bound of §3 and the quantitative
small-prime error and sets of §4. -/
theorem main_pointwise : MainStatement := by
  intro d F hd hdeg hirr
  have h := main_seven hd hdeg hirr (tau d) (tau_pos hd)
  rw [show 7 * tau d - tau d = proportion d by unfold proportion; ring] at h
  exact h

end PrimeFactors
