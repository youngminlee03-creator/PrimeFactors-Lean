import PrimeFactors.ZFPositive

/-!
# The classical logarithmic zero-free region

Apply the 3,4,1 inequality up to twice the target height, then shrink
the zero-free strip by a factor of two. Every possible singularity in
the local estimate is now at distance at least b/(2 log T).
-/

noncomputable section
namespace PrimeFactors
open Filter Real ZF

/-- A logarithmic zero-free region and logarithmic derivative bound
for the regularized function H(s) = (s−1)ζ(s). -/
theorem zero_free {H : ℂ → ℂ} {a : ℝ} (h : ZFInput H a) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℂ,
      1 - b / Real.log T ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
      H s ≠ 0 ∧ ‖deriv H s / H s‖ ≤ C * Real.log T ^ 2 := by
  obtain ⟨r,K,hr,hr',hK,hc⟩ := vertical_control h
  obtain ⟨b,hb,hbr,hzero⟩ := zero_free_double h hr hK hc
  obtain ⟨D,hD,hright⟩ := right_bound h hr
  let C := max D (K + 2*K/b)
  have hC : 0 < C := hD.trans_le (le_max_left _ _)
  refine ⟨b/2,C,by positivity,hC,?_⟩
  filter_upwards [hc,hzero,hright,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hctrl hregion hright' ht hL
  intro s hs hs' hi
  let L := Real.log T
  let u := b / 2 / L
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hu : 0 < u := by unfold u; positivity
  have hub : u ≤ b/2 := div_le_self (by positivity) hL
  have hu' : b / Real.log T = 2*u := by unfold u L; ring
  have hL' : L ≤ L^2 := by rw [sq]; exact le_mul_of_one_le_left hl.le hL
  change 1-u ≤ s.re at hs
  change H s ≠ 0 ∧ ‖deriv H s / H s‖ ≤ C * L^2
  by_cases hx : 1+r/4 ≤ s.re
  · exact ⟨h.right s (by linarith), (hright' s hx hs' hi).trans
      (mul_le_mul (le_max_left _ _) hL' hl.le hC.le)⟩
  have hz : dist s (pt (1+r/4) s.im) ≤ r/2 := by
    rw [dist_pt_im, abs_le]
    constructor <;> linarith
  have hsep (ρ : ℂ) (_hρ : ρ ∈ Metric.ball (pt (1+r/4) s.im) r) (h0 : H ρ = 0) :
      u ≤ dist s ρ := by
    by_contra! hd
    have h₁ := abs_lt.mp ((dist_re_le s ρ).trans_lt hd)
    have h₂ := abs_lt.mp ((dist_im_le s ρ).trans_lt hd)
    have h₃ := abs_le.mp hi
    exact hregion ρ (by rw [hu']; linarith) (abs_le.mpr (by constructor <;> linarith)) h0
  obtain ⟨hne, hlog⟩ := (hctrl s.im (by linarith)).bound s hz u hu hsep
  refine ⟨hne,hlog.trans ?_⟩
  calc
    K * L + K * L / u ≤ K * L^2 + K * L / u :=
      add_le_add_right (mul_le_mul_of_nonneg_left hL' hK.le) _
    _ = (K + 2*K/b) * L^2 := by unfold u; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end PrimeFactors
