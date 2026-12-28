import PrimeFactors.PerronSeries
import PrimeFactors.ZF

/-! # Uniform bound on the right edge of the Perron contour -/

noncomputable section
namespace PrimeFactors.Perron
open Filter Complex

theorem reg_diff {H : ℂ → ℂ} {a : ℝ} (h : ZFInput H a) {z : ℂ} (hz : 1 - a < z.re)
    (hne : H z ≠ 0) : DifferentiableAt ℂ (fun s => deriv H s / H s) z := by
  have hd : DifferentiableOn ℂ H {s : ℂ | 1 - a < s.re} :=
    fun s hs => (h.hol s hs).differentiableWithinAt
  have ha := hd.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hz)
  exact ha.deriv.differentiableAt.div (h.hol z hz) hne

private theorem series_majorant (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {σ t : ℝ}
    (hs : LSeriesSummable (coeff f) (line σ t)) :
    ‖LSeries (coeff f) (line σ t)‖ ≤ ‖LSeries (coeff f) σ‖ := by
  have hterm (n : ℕ) :
      LSeries.term (coeff f) σ n = (‖LSeries.term (coeff f) (line σ t) n‖ : ℂ) := by
    rw [LSeries.norm_term_eq, line_re]
    by_cases hn : n = 0
    · simp [hn]
    rw [if_neg hn, LSeries.term_of_ne_zero hn, coeff, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hf _), ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast]
  apply (norm_tsum_le_tsum_norm hs.norm).trans
  unfold LSeries
  simp_rw [hterm, ← ofReal_tsum, norm_real, Real.norm_eq_abs]
  exact le_abs_self _

private theorem pole_bound {z : ℂ} (hz : 1 < z.re) :
    ‖1 / (z - 1)‖ ≤ 1 / (z.re - 1) := by
  rw [norm_div,norm_one]
  exact one_div_le_one_div_of_le (sub_pos.mpr hz) (by simpa using re_le_norm (z-1))

/-- Positivity controls the whole vertical line by the value at the real
point. A single fixed height in the zero-free estimate controls that point. -/
theorem right_majorant {H : ℂ → ℂ} {a : ℝ} (h : ZFInput H a)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hs : ∀ z : ℂ, 1 < z.re → LSeriesSummable (coeff f) z)
    (he : ∀ z : ℂ, 1 < z.re → zfLog H z = LSeries (coeff f) z) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 → ∀ t : ℝ,
      ‖deriv H (line σ t) / H (line σ t)‖ ≤ D / (σ-1) := by
  obtain ⟨b,C,hb,hC,hreg⟩ := zero_free h
  obtain ⟨T,hT,hreg⟩ := ((eventually_gt_atTop (1:ℝ)).and hreg).exists
  have hL := Real.log_pos hT
  have hb' := div_pos hb hL
  refine ⟨2 + C * Real.log T ^ 2, by positivity, ?_⟩
  intro σ hσ hσ' t
  have hσ₀ : 1 < (σ : ℂ).re := hσ
  have hz : 1 < (line σ t).re := by rwa [line_re]
  have h₁ := (hreg σ (by rw [ofReal_re]; linarith) hσ'
    (by rw [ofReal_im,abs_zero]; linarith)).2
  have h₂ := series_majorant f hf (hs _ hz)
  rw [← he _ hz, ← he _ hσ₀] at h₂
  have h₃ : ‖zfLog H σ‖ ≤ 1/(σ-1) + C * Real.log T ^ 2 :=
    (norm_sub_le _ _).trans (add_le_add (pole_bound hσ₀) h₁)
  have hp := pole_bound hz
  rw [line_re] at hp
  have h₄ : deriv H (line σ t) / H (line σ t) = 1 / (line σ t - 1) - zfLog H (line σ t) := by
    rw [zfLog,sub_sub_cancel]
  rw [h₄]
  refine (norm_sub_le _ _).trans ((add_le_add hp (h₂.trans h₃)).trans ?_)
  rw [add_div]
  have h₅ : C * Real.log T ^ 2 ≤ C * Real.log T ^ 2 / (σ-1) := by
    rw [le_div_iff₀ (sub_pos.mpr hσ)]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  rw [← add_assoc, ← add_div, one_add_one_eq_two]
  exact add_le_add le_rfl h₅

end PrimeFactors.Perron
