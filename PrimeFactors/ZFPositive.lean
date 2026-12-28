import PrimeFactors.ZFGrowth

/-!
# Excluding a zero with the 3,4,1 positivity inequality

At height t of a putative zero β+it we test at σ=1+8w, where w=b/log T.
The zero contributes at least 4/(9w) against a pole term of 3/(8w).
-/

noncomputable section
namespace PrimeFactors.ZF
open Metric Set Filter Complex

variable {H : ℂ → ℂ} {a r K q w L T b : ℝ}

theorem near_one (h : ZFInput H a) :
    ∃ q : ℝ, 0 < q ∧ ∀ s : ℂ, |s.re-1| ≤ q → |s.im| ≤ q → H s ≠ 0 := by
  have h1 := h.hol 1 (by rw [one_re]; linarith [h.ha])
  obtain ⟨ε,hε,hne⟩ := Metric.eventually_nhds_iff.mp (h1.continuousAt.eventually_ne h.one)
  refine ⟨ε/3, by positivity, fun s hr hi => hne ?_⟩
  rw [dist_eq_norm]
  refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [sub_re, sub_im, one_re, one_im, sub_zero]
  linarith

private theorem pole_horizontal (σ : ℝ) (z : ℂ) :
    (1 / (pt σ z.im - z)).re = 1 / (σ - z.re) := by
  have he : pt σ z.im - z = ((σ - z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [he, ← ofReal_one, ← ofReal_div, ofReal_re]

private theorem pole_off_axis {t : ℝ} (σ : ℝ) (hq : 0 < q) (ht : q ≤ |t|) :
    (1 / (pt σ t - 1)).re ≤ 1 / q := by
  refine (re_le_norm _).trans ?_
  rw [norm_div, norm_one]
  apply one_div_le_one_div_of_le hq
  refine ht.trans ?_
  simpa only [sub_im, pt_im, one_im, sub_zero] using abs_im_le_norm (pt σ t - 1)

private theorem positivity_contradiction (hL : 1 ≤ L) (hK : 0 < K) (hq : 0 < q)
    (hw : 0 < w) (hb : w*L ≤ 1 / (200 * (K + 1/q)))
    (he : 4 * (1 / (9*w)) - 3 * (1 / (8*w)) ≤ 8 * (K*L) + 5 * (1/q)) :
    False := by
  rw [show 4 * (1 / (9*w)) - 3 * (1 / (8*w)) = (5/72)/w by field_simp; ring] at he
  have h₁ := (div_le_iff₀ hw).mp he
  have h₂ : 8 * (K*L) + 5 * (1/q) ≤ 8 * (K+1/q) * L := by
    linarith only [mul_le_mul_of_nonneg_left hL (one_div_pos.mpr hq).le, one_div_pos.mpr hq]
  have h₃ := (le_div_iff₀ (show 0 < 200 * (K + 1/q) by positivity)).mp hb
  linarith only [h₁.trans (mul_le_mul_of_nonneg_right h₂ hw.le), h₃]

private theorem zero_excluded (h : ZFInput H a)
    (hK : 0 < K) (hq : 0 < q) (hL : 1 ≤ L) (ht : 0 < T)
    (hne : ∀ s : ℂ, |s.re-1| ≤ q → |s.im| ≤ q → H s ≠ 0)
    (hc : ∀ t : ℝ, |t| ≤ 4*T → Control H (pt (1+r/4) t) r (K*L) (K*L))
    (hw : 0 < w) (hwq : w ≤ q) (hwr : w ≤ r/32)
    (hb : w*L ≤ 1 / (200 * (K+1/q)))
    (ρ : ℂ) (hβ : 1-w ≤ ρ.re) (hi : |ρ.im| ≤ 2*T) : H ρ ≠ 0 := by
  intro hzero
  have hβ' : ρ.re ≤ 1 := le_of_not_gt fun hgt => h.right ρ hgt hzero
  have hti : q ≤ |ρ.im| := le_of_not_gt fun he =>
    hne ρ (abs_le.mpr (by constructor <;> linarith)) he.le hzero
  let σ := 1 + 8*w
  have hσ : 1 < σ := by unfold σ; linarith
  have hdist (t : ℝ) : dist (pt σ t) (pt (1+r/4) t) ≤ r/2 := by
    rw [dist_pt, abs_le]
    unfold σ
    constructor <;> linarith
  have hρ : ρ ∈ ball (pt (1+r/4) ρ.im) r := by
    rw [mem_ball, dist_pt_im, abs_lt]
    constructor <;> linarith
  have hbase (t : ℝ) (ht' : |t| ≤ 4*T) :
      - (K*L) ≤ (deriv H (pt σ t) / H (pt σ t)).re :=
    (hc t ht').base _ (hdist t) (by simpa using hσ)
  have hreal : (zfLog H σ).re ≤ 1/(8*w) + K*L := by
    have hp := pole_horizontal σ 1
    rw [one_im, pt_zero, one_re, show σ - 1 = 8*w by unfold σ; ring] at hp
    have h0 := hbase 0 (by rw [abs_zero]; positivity)
    rw [pt_zero] at h0
    rw [zfLog, sub_re, hp]
    linarith
  have hdouble : (zfLog H (pt σ (2*ρ.im))).re ≤ 1/q + K*L := by
    have hd : |2*ρ.im| = 2*|ρ.im| := by rw [abs_mul, abs_of_pos zero_lt_two]
    have hp := pole_off_axis (t := 2*ρ.im) σ hq (by linarith)
    have h2 := hbase (2*ρ.im) (by linarith)
    rw [zfLog, sub_re]
    linarith only [hp,h2]
  have hsingle : (zfLog H (pt σ ρ.im)).re ≤ 1/q + K*L - 1/(9*w) := by
    have hp := pole_off_axis σ hq hti
    have h1 := (hc ρ.im (by linarith)).root ρ hρ hzero _ (hdist ρ.im) (by simpa using hσ)
    rw [pole_horizontal] at h1
    have hinv : 1/(9*w) ≤ 1/(σ - ρ.re) :=
      one_div_le_one_div_of_le (by linarith) (by unfold σ; linarith)
    rw [zfLog, sub_re]
    linarith only [hp,h1,hinv]
  have hpos : 0 ≤ 3 * (zfLog H σ).re + 4 * (zfLog H (pt σ ρ.im)).re +
      (zfLog H (pt σ (2*ρ.im))).re := h.pos σ ρ.im hσ
  exact positivity_contradiction hL hK hq hw hb (by
    linarith only [hpos,hreal,hsingle,hdouble])

theorem zero_free_double (h : ZFInput H a) (hr : 0 < r) (hK : 0 < K)
    (hc : ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, |t| ≤ 4*T →
      Control H (pt (1+r/4) t) r (K*Real.log T) (K*Real.log T)) :
    ∃ b : ℝ, 0 < b ∧ b ≤ r/32 ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℂ,
      1 - b / Real.log T ≤ s.re → |s.im| ≤ 2*T → H s ≠ 0 := by
  obtain ⟨q,hq,hne⟩ := near_one h
  let b := min (r/32) (min q (1 / (200 * (K+1/q))))
  have hb : 0 < b := lt_min (by positivity) (lt_min hq (by positivity))
  refine ⟨b,hb,min_le_left _ _,?_⟩
  filter_upwards [hc,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with T hctrl hl ht
  have hl' := zero_lt_one.trans_le hl
  have hw : b / Real.log T ≤ b := div_le_self hb.le hl
  have hq' : b ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  refine zero_excluded h hK hq hl ht hne hctrl (by positivity) (hw.trans hq')
    (hw.trans (min_le_left _ _)) ?_
  rw [div_mul_cancel₀ _ hl'.ne']
  exact (min_le_right _ _).trans (min_le_right _ _)

end PrimeFactors.ZF
