import PrimeFactors.Landau
import PrimeFactors.IdealMangoldtBase
import Mathlib.Analysis.MellinTransform

/-!
# Analytic continuation near the line of absolute convergence

Remove the main term of the ideal counting function before taking its Mellin
transform. The power saving gives absolute convergence beyond the original
half-plane. Multiplication by s − 1 removes the pole, and the resulting
function has polynomial growth in a slightly smaller half-plane.
-/

noncomputable section
namespace PrimeFactors
open NumberField Ideal Filter Topology Set MeasureTheory Asymptotics
variable (K : Type) [Field K] [NumberField K]

private def idealRem : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator
    (fun x => (idealA K x : ℂ) - (dedekindZeta_residue K : ℂ) * x)

private theorem idealRem_local :
    LocallyIntegrableOn (idealRem K) (Ioi 0) volume := by
  have hA : LocallyIntegrable (fun x => (idealA K x : ℂ)) volume := by
    apply locallyIntegrable_iff.mpr
    intro k hk
    have h := locallyIntegrable_iff.mp ((idealA_mono K).locallyIntegrable (μ := volume)) k hk
    exact Complex.ofRealCLM.integrable_comp h
  have hc : Continuous (fun x : ℝ => (dedekindZeta_residue K : ℂ) * x) := by fun_prop
  exact ((hA.sub hc.locallyIntegrable).indicator measurableSet_Ioi).locallyIntegrableOn _

private theorem idealRem_zero (b : ℝ) :
    idealRem K =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [(eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with x hx
  rw [idealRem, indicator_of_notMem (notMem_Ioi.mpr hx.le), norm_zero, zero_mul]

private theorem idealRem_norm {x : ℝ} (hx : 1 < x) :
    ‖idealRem K x‖ = |idealA K x - dedekindZeta_residue K * x| := by
  rw [idealRem, indicator_of_mem (mem_Ioi.mpr hx), ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

private theorem idealRem_top {a C : ℝ}
    (h : ∀ x : ℝ, 1 ≤ x → |idealA K x - dedekindZeta_residue K * x| ≤ C * x ^ (1 - a)) :
    idealRem K =O[atTop] (fun x : ℝ => x ^ (-(a-1))) := by
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [idealRem_norm K hx, neg_sub, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx).le _)]
  exact h x hx.le

private theorem idealRem_mellin {a C : ℝ}
    (h : ∀ x : ℝ, 1 ≤ x → |idealA K x - dedekindZeta_residue K * x| ≤ C * x ^ (1 - a))
    {s : ℂ} (hs : 1 - a < s.re) :
    MellinConvergent (idealRem K) (-s) ∧
      DifferentiableAt ℂ (fun z => mellin (idealRem K) (-z)) s := by
  have ht : (-s).re < a - 1 := by rw [Complex.neg_re]; linarith
  have hb : (-s).re - 1 < (-s).re := by linarith
  have htop := idealRem_top K h
  have hbot := idealRem_zero K ((-s).re - 1)
  refine ⟨mellinConvergent_of_isBigO_rpow (idealRem_local K) htop ht hbot hb, ?_⟩
  exact (mellin_differentiableAt_of_isBigO_rpow (idealRem_local K) htop ht hbot hb).comp
    (f := fun z : ℂ => -z) s differentiableAt_id.neg

private theorem idealRem_integral (s : ℂ) :
    mellin (idealRem K) (-s) =
      ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (-s - 1) * idealRem K t := by
  rw [mellin]
  simp only [smul_eq_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (1 : ℝ))]
  · intro t ht
    rw [idealRem, indicator_of_notMem ht, mul_zero]
  · intro t ht
    have ht' : t ∉ Ioi (1 : ℝ) := fun h => ht (Ioi_subset_Ioi zero_le_one h)
    rw [idealRem, indicator_of_notMem ht', mul_zero]

private theorem idealRem_uniform {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (h : ∀ x : ℝ, 1 ≤ x → |idealA K x - dedekindZeta_residue K * x| ≤ C * x ^ (1 - a))
    {s : ℂ} (hs : 1 - a / 2 < s.re) :
    ‖mellin (idealRem K) (-s)‖ ≤ C * (2 / a) := by
  have hexp : -1 - a / 2 < -1 := by linarith
  have hg : Integrable (fun t : ℝ => C * t ^ (-1 - a/2)) (volume.restrict (Ioi 1)) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one) _
  rw [idealRem_integral]
  refine le_trans (norm_integral_le_of_norm_le hg ?_) ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with t ht
    have ht' : 1 < t := ht
    have ht0 := zero_lt_one.trans ht'
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, idealRem_norm K ht']
    refine (mul_le_mul_of_nonneg_left (h t ht'.le) (by positivity)).trans ?_
    rw [mul_left_comm, ← Real.rpow_add ht0, Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht'.le (by linarith)) hC.le
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow]
    rw [show -1 - a/2 + 1 = -(a/2) by ring, neg_div_neg_eq, div_div_eq_mul_div, one_mul]

private theorem ideal_series_integral {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = s * ∫ t : ℝ in Ioi 1, (idealA K t : ℂ) * (t : ℂ) ^ (-(s+1)) := by
  obtain ⟨M,_,hM⟩ := idealA_linear K
  refine (LSeries_eq_mul_integral (idealCoeff K) zero_le_one hs (idealCoeff_summable K hs)
    (IsBigO.of_bound M ?_)).trans ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have he := idealCoeff_sum K (Nat.one_le_cast.mpr hn)
    rw [Nat.floor_natCast] at he
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (idealA_nonneg K _),
      Real.rpow_one, Real.norm_natCast]
    exact hM n (Nat.cast_nonneg _)
  · congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [idealCoeff_sum K (le_of_lt ht)]

private theorem ideal_series_split {s : ℂ} (hs : 1 < s.re)
    (hconv : MellinConvergent (idealRem K) (-s)) :
    dedekindZeta K s = s *
      (mellin (idealRem K) (-s) + (dedekindZeta_residue K : ℂ) / (s-1)) := by
  have hs' : (-s).re < -1 := by rw [Complex.neg_re]; linarith
  have he : Integrable (fun t : ℝ => (t : ℂ) ^ (-s - 1) * idealRem K t)
      (volume.restrict (Ioi 1)) :=
    IntegrableOn.mono_set hconv (Ioi_subset_Ioi zero_le_one)
  have hg : Integrable (fun t : ℝ => (dedekindZeta_residue K : ℂ) * (t : ℂ) ^ (-s))
      (volume.restrict (Ioi 1)) :=
    Integrable.const_mul (integrableOn_Ioi_cpow_of_lt hs' zero_lt_one) _
  have hmain : (∫ t : ℝ in Ioi 1, (dedekindZeta_residue K : ℂ) * (t : ℂ) ^ (-s)) =
      (dedekindZeta_residue K : ℂ) / (s-1) := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hs' zero_lt_one,
      Complex.ofReal_one, Complex.one_cpow, show -s + 1 = -(s-1) by ring, neg_div_neg_eq,
      mul_one_div]
  rw [ideal_series_integral K hs, idealRem_integral, ← hmain, ← integral_add he hg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 := zero_lt_one.trans (show 1 < t from ht)
  have hc : (t : ℂ) ^ (-s - 1) * (t : ℂ) = (t : ℂ) ^ (-s) := by
    simpa only [Complex.cpow_one, sub_add_cancel] using
      (Complex.cpow_add (-s-1) 1 (Complex.ofReal_ne_zero.mpr ht0.ne')).symm
  rw [idealRem, indicator_of_mem ht, show -(s+1) = -s-1 by ring, ← hc]
  ring

private theorem regular_growth {W ρ : ℝ} (hW : 0 ≤ W) (hρ : 0 ≤ ρ)
    {s v : ℂ} (hv : ‖v‖ ≤ W) :
    ‖s * ((s-1)*v + ρ)‖ ≤ (2 + W + ρ) * (‖s‖ + 2) ^ (2 + W + ρ) := by
  have hn : 0 ≤ ‖s‖ := norm_nonneg _
  have hs1 : ‖s-1‖ ≤ ‖s‖ + 1 := by simpa using norm_sub_le s 1
  have hs2 : 1 ≤ ‖s‖ + 2 := by linarith
  have he : ‖(s-1) * v + ρ‖ ≤ (‖s‖ + 2) * (2 + W + ρ) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]
    refine (add_le_add (mul_le_mul hs1 hv (norm_nonneg _) (by positivity)) (le_refl ρ)).trans ?_
    nlinarith
  rw [norm_mul]
  calc
    _ ≤ (‖s‖ + 2) * ((‖s‖ + 2) * (2 + W + ρ)) :=
      mul_le_mul (by linarith) he (norm_nonneg _) (by positivity)
    _ = (2 + W + ρ) * (‖s‖ + 2) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs2 (by linarith)) (by positivity)

/-- The pole-removed Dedekind zeta function extends across Re(s) = 1
and has polynomial growth uniformly on a strip containing this line. -/
theorem ideal_continuation :
    ∃ H : ℂ → ℂ, ∃ a : ℝ, 0 < a ∧
      (∀ s : ℂ, 1 - a < s.re → DifferentiableAt ℂ H s) ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, 1 - a < s.re → s.re ≤ 4 →
        ‖H s‖ ≤ C * (‖s‖ + 2) ^ C) ∧
      H 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → H s = (s-1) * dedekindZeta K s) := by
  obtain ⟨a,C,ha,_,hC,h⟩ := idealA_power K
  let H := fun s : ℂ =>
    s * ((s-1) * mellin (idealRem K) (-s) + (dedekindZeta_residue K : ℂ))
  refine ⟨H, a/2, by positivity, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hd := (idealRem_mellin K h (s := s) (by linarith)).2
    exact differentiableAt_id.mul (((differentiableAt_id.sub_const 1).mul hd).add_const _)
  · have hρ := dedekindZeta_residue_pos K
    have hW : 0 < C * (2/a) := by positivity
    refine ⟨2 + C * (2/a) + dedekindZeta_residue K, by linarith, fun s hs _ => ?_⟩
    exact regular_growth hW.le hρ.le (idealRem_uniform K ha hC h hs)
  · simpa [H] using dedekindZeta_residue_ne_zero K
  · intro s hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by intro he; rw [he, Complex.one_re] at hs; exact lt_irrefl _ hs)
    have hconv := (idealRem_mellin K h (s := s) (by linarith)).1
    unfold H
    rw [ideal_series_split K hs hconv]
    field_simp

end PrimeFactors
