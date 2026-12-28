import PrimeFactors.IdealMangoldtSeries
import PrimeFactors.ZFGrowth
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The logarithmic derivative and nonvanishing for Dedekind zeta

To avoid dividing by a possible zero, first differentiate the product
ζ(σ)ζ(σ+it) using the Dirichlet convolution identity. Its squared
modulus is nonincreasing for σ>1 and tends to one at infinity.
-/

noncomputable section
namespace PrimeFactors
open NumberField Ideal Complex Filter Topology ZF

variable (K : Type) [Field K] [NumberField K]

private def idealL (s : ℂ) := LSeries (fun n => (idealMangoldt K n : ℂ)) s

private theorem idealL_term (σ t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (LSeries.term (fun k => (idealMangoldt K k : ℂ)) (pt σ t) n).re =
      idealMangoldt K n * Real.exp (-(Real.log n * σ)) * Real.cos (Real.log n * t) := by
  have hlog : log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [ofReal_log (Nat.cast_nonneg _), ofReal_natCast]
  rw [LSeries.term_of_ne_zero hn, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), hlog,
    div_eq_mul_inv, ← exp_neg, re_ofReal_mul, exp_re, neg_re, neg_im, re_ofReal_mul,
    im_ofReal_mul, pt_re, pt_im, Real.cos_neg, mul_assoc]

private theorem idealL_pos {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ (idealL K σ).re + (idealL K (pt σ t)).re ∧
    0 ≤ 3 * (idealL K σ).re + 4 * (idealL K (pt σ t)).re + (idealL K (pt σ (2*t))).re := by
  have hs (y : ℝ) : HasSum
      (fun n => (LSeries.term (fun k => (idealMangoldt K k : ℂ)) (pt σ y) n).re)
      (idealL K (pt σ y)).re := hasSum_re
    (idealMangoldt_summable K (s := pt σ y) (by simpa using hσ)).hasSum
  rw [← pt_zero σ]
  constructor
  · refine ((hs 0).add (hs t)).nonneg ?_
    intro n
    by_cases hn : n = 0
    · simp [hn]
    rw [idealL_term K σ 0 hn, idealL_term K σ t hn, mul_zero, Real.cos_zero, ← mul_add]
    exact mul_nonneg (mul_nonneg (idealMangoldt_nonneg K n) (Real.exp_pos _).le)
      (by linarith [Real.neg_one_le_cos (Real.log n * t)])
  · refine (((hs 0).mul_left 3).add ((hs t).mul_left 4) |>.add (hs (2*t))).nonneg ?_
    intro n
    by_cases hn : n = 0
    · simp [hn]
    rw [idealL_term K σ 0 hn, idealL_term K σ t hn, idealL_term K σ (2*t) hn,
      mul_zero, Real.cos_zero, mul_left_comm (Real.log n) 2 t, Real.cos_two_mul]
    convert mul_nonneg
      (mul_nonneg (idealMangoldt_nonneg K n) (Real.exp_pos (-(Real.log n * σ))).le)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg (1 + Real.cos (Real.log n * t)))) using 1
    ring

private theorem zeta_limit (t : ℝ) :
    Tendsto (fun σ : ℝ => dedekindZeta K (pt σ t)) atTop (𝓝 1) := by
  let f := fun (σ : ℝ) (n : ℕ) => LSeries.term (idealCoeff K) (pt σ t) n
  let g := fun n : ℕ => if n = 1 then (1 : ℂ) else 0
  have hg : (∑' n, g n) = 1 := by simp [g]
  have hs := (idealCoeff_summable K (s := 2) (by norm_num)).norm
  have hab (n : ℕ) : Tendsto (fun σ : ℝ => f σ n) atTop (𝓝 (g n)) := by
    by_cases h0 : n = 0
    · simp [h0,f,g]
    by_cases h1 : n = 1
    · have hone : idealCoeff K 1 = 1 := by simp [idealCoeff, Ideal.absNorm_eq_one_iff]
      simp [h1,f,g,hone]
    have hn : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have htop : Tendsto (fun σ : ℝ => (n : ℝ) ^ σ) atTop atTop := by
      simp_rw [Real.rpow_def_of_pos (zero_lt_one.trans hn)]
      exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (Real.log_pos hn))
    rw [show g n = 0 from if_neg h1, tendsto_zero_iff_norm_tendsto_zero]
    simp only [f,LSeries.norm_term_eq,if_neg h0,pt_re]
    exact tendsto_const_nhds.div_atTop htop
  have hbound : ∀ᶠ σ : ℝ in atTop, ∀ n, ‖f σ n‖ ≤ ‖LSeries.term (idealCoeff K) 2 n‖ := by
    filter_upwards [eventually_ge_atTop (2:ℝ)] with σ hσ
    intro n
    exact LSeries.norm_term_le_of_re_le_re _ (by simpa using hσ) n
  rw [← hg]
  exact tendsto_tsum_of_dominated_convergence (f := f) hs hab hbound

private theorem zeta_hasDeriv {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (dedekindZeta K) (-(idealL K s * dedekindZeta K s)) s := by
  have hd : DifferentiableAt ℂ (dedekindZeta K) s :=
    (LSeries_hasDerivAt (f := idealCoeff K) (s := s)
      ((idealCoeff_abscissa K).trans_lt (EReal.coe_lt_coe_iff.mpr hs))).differentiableAt
  unfold idealL
  rw [idealMangoldt_mul K hs, neg_neg]
  exact hd.hasDerivAt

private theorem horizontal_deriv {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => dedekindZeta K (pt x t))
      (-(idealL K (pt σ t) * dedekindZeta K (pt σ t))) σ := by
  have h := zeta_hasDeriv K (s := pt σ t) (by simpa using hσ)
  have h' := (hasDerivAt_id' (σ : ℂ)).add_const ((t : ℂ) * I)
  simpa only [Function.comp_def, mul_one] using (h.comp (σ : ℂ) h').comp_ofReal

private def zetaProduct (t σ : ℝ) := dedekindZeta K σ * dedekindZeta K (pt σ t)

private theorem zetaProduct_deriv {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => ‖zetaProduct K t x‖ ^ 2)
      (-2 * ((idealL K σ).re + (idealL K (pt σ t)).re) * ‖zetaProduct K t σ‖^2) σ := by
  have h₁ := horizontal_deriv K hσ 0
  simp only [pt_zero] at h₁
  have hd : HasDerivAt (zetaProduct K t)
      (- (idealL K σ + idealL K (pt σ t)) * zetaProduct K t σ) σ := by
    refine (h₁.mul (horizontal_deriv K hσ t)).congr_deriv ?_
    unfold zetaProduct
    ring
  refine hd.norm_sq.congr_deriv ?_
  rw [Complex.inner, mul_assoc, mul_conj, re_mul_ofReal, neg_re, add_re, normSq_eq_norm_sq]
  ring

/-- Nonvanishing with a uniform lower bound on each vertical line.
No division by ζ is used to prove this estimate. -/
theorem dedekindZeta_product_lower {s : ℂ} (hs : 1 < s.re) :
    1 ≤ ‖dedekindZeta K s.re‖ * ‖dedekindZeta K s‖ := by
  let t := s.im
  let f (σ : ℝ) := ‖zetaProduct K t σ‖^2
  have hdiff : DifferentiableOn ℝ f (Set.Ioi 1) :=
    fun _ hσ => (zetaProduct_deriv K hσ t).differentiableAt.differentiableWithinAt
  have hmono : AntitoneOn f (Set.Ioi 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi _) hdiff.continuousOn
      (hdiff.mono interior_subset) ?_
    intro σ hσ
    have hσ' : 1 < σ := interior_subset hσ
    rw [show deriv f σ = _ from (zetaProduct_deriv K hσ' t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (idealL_pos K hσ' t).1) (sq_nonneg _)
  have hlim : Tendsto f atTop (𝓝 1) := by
    have h := ((zeta_limit K 0).mul (zeta_limit K t)).norm.pow 2
    simpa only [pt_zero, one_mul, norm_one, one_pow] using h
  have he : 1 ≤ f s.re := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop s.re] with x hx
    exact hmono hs (hs.trans_le hx) hx
  unfold f zetaProduct t at he
  rw [pt_eta, norm_mul] at he
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by simpa using he)

theorem dedekindZeta_right_ne {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  intro he
  have h := dedekindZeta_product_lower K hs
  rw [he,norm_zero,mul_zero] at h
  exact one_pos.not_ge h

private theorem regularized_eq {H : ℂ → ℂ}
    (he : ∀ s : ℂ, 1 < s.re → H s = (s-1) * dedekindZeta K s)
    (s : ℂ) (hs : 1 < s.re) : zfLog H s = idealL K s := by
  have hd := ((hasDerivAt_id' s).sub_const 1).mul (zeta_hasDeriv K hs)
  have he' : H =ᶠ[𝓝 s] (fun x : ℂ => x-1) * dedekindZeta K := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    exact he z hz
  have h₁ : s - 1 ≠ 0 := sub_ne_zero.mpr (fun hz => hs.ne (by simp [hz]))
  have h₂ := dedekindZeta_right_ne K hs
  rw [zfLog, (hd.congr_of_eventuallyEq he').deriv, he s hs, one_mul]
  field_simp
  ring

variable {K}

/-- The half-plane estimates in the classical zero-free region come
from positivity of the ideal von Mangoldt coefficients. -/
theorem ideal_ZF {H : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hol : ∀ s : ℂ, 1 - a < s.re → DifferentiableAt ℂ H s)
    (hg : ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, 1 - a < s.re → s.re ≤ 4 →
      ‖H s‖ ≤ C * (‖s‖ + 2) ^ C)
    (hone : H 1 ≠ 0)
    (he : ∀ s : ℂ, 1 < s.re → H s = (s-1) * dedekindZeta K s) :
    ZFInput H a ∧ ∀ s : ℂ, 1 < s.re → zfLog H s =
      LSeries (fun n => (idealMangoldt K n : ℂ)) s := by
  have heq := regularized_eq K he
  refine ⟨⟨ha,hol,hg,hone,?_,?_,?_⟩,heq⟩
  · intro s hs
    rw [he s hs]
    exact mul_ne_zero (sub_ne_zero.mpr (fun hz => hs.ne (by simp [hz])))
      (dedekindZeta_right_ne K hs)
  · intro σ hσ
    have hζ : 0 < ‖dedekindZeta K σ‖ :=
      norm_pos_iff.mpr (dedekindZeta_right_ne K (by simpa using hσ))
    refine ⟨(σ-1) / ‖dedekindZeta K σ‖, div_pos (sub_pos.mpr hσ) hζ,?_⟩
    intro s hs
    have hs' := hσ.trans_eq hs.symm
    have h := dedekindZeta_product_lower K hs'
    rw [hs] at h
    have hn : σ - 1 ≤ ‖s-1‖ := by
      simpa only [sub_re,one_re,hs] using re_le_norm (s-1)
    rw [he s hs', norm_mul, div_le_iff₀ hζ]
    exact (le_mul_of_one_le_right (sub_pos.mpr hσ).le h).trans
      ((mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by ring))
  · intro σ t hσ
    change 0 ≤ 3 * (zfLog H σ).re + 4 * (zfLog H (pt σ t)).re +
      (zfLog H (pt σ (2*t))).re
    rw [heq _ (by simpa using hσ), heq _ (by simpa using hσ), heq _ (by simpa using hσ)]
    exact (idealL_pos K hσ t).2

end PrimeFactors
