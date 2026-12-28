import PrimeFactors.Exceptional
import PrimeFactors.LightCRT
import PrimeFactors.AvgDecay
import PrimeFactors.LightRow

/-!
# An unconditional proof of the exponential sum estimate

The triangle inequality is applied to the exceptional indices in each row.
On the other indices the iterated shift average is small for each prime
divisor. This replaces the pointwise estimate in Lemma 3.3.
-/

noncomputable section
namespace PrimeFactors
open Real Finset Filter
open scoped Classical ComplexConjugate

theorem actual_row_bound {F : Polynomial ℤ} {d h l : ℕ} {X C : ℝ} {b : ℕ × ℕ}
    {a : Assignment} (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hx : 1 < X) (hl : 3 ≤ Real.log X) (hb : b ∈ boxes (samples F d X) X)
    (hlarge : (F.leadingCoeff.natAbs : ℝ) < X ^ lowerExp d) (hC : 1 ≤ C)
    (hB : 1 < boxB d X b)
    (hbig : ((max (poleLimit d) F.leadingCoeff.natAbs : ℕ) : ℝ) <
      boxB d X b ^ (0.48 : ℝ))
    (hr : (a.makeRow (block (samples F d X) X b) h l).bounds d (boxB d X b)
        (boxY d X b) C RationalData)
    (hs : RowSplits a (block (samples F d X) X b) d h l) :
    ‖(a.makeRow (block (samples F d X) X b) h l).total (boxB d X b)‖ ≤
      2 * (5 + C + avgConstant d + exceptionCoeff d) ^ 3 * boxB d X b * boxY d X b /
        boxB d X b ^ saving d := by
  have hY : 0 ≤ boxY d X b :=
    le_trans (rpow_pos_of_pos (zero_lt_one.trans hx) _).le (le_max_right _ _)
  refine light_row_bound (lightIndex a d h l) hB.le hY hC (avgConstant_nonneg d)
    (exceptionCoeff_nonneg d) hr (exceptional_indices hd hdeg hx hl hb hlarge hB hbig hs) ?_
  intro c _ i hi hlight i' hi' _ hne
  have hi₀ : i ∈ a.rightSet (block (samples F d X) X b) l := (mem_filter.mp hi).1
  have hi₀' : i' ∈ a.rightSet (block (samples F d X) X b) l := (mem_filter.mp hi').1
  have hi₁ := (mem_filter.mp hi₀).1
  have hi₁' := (mem_filter.mp hi₀').1
  obtain ⟨hsq,hc,_⟩ := right_root_data hd hdeg hx hl hlarge hi₁
  obtain ⟨hsq',hc',_⟩ := right_root_data hd hdeg hx hl hlarge hi₁'
  obtain ⟨p,P,W,he,hp,hk,hlo,hhi,hf,hw,hper,hsmall⟩ :=
    lightData_rowV hne hsq hsq' hc hc' (sharp_prime_bounds hd hx hl hi₁)
      (sharp_prime_bounds hd hx hl hi₁') (hs i hi₀) (hs i' hi₀') hlight
  have hcorr := avg_correlation P W hd hp hB hk hlo hhi hf hw hper hsmall
  rw [← he] at hcorr
  exact hcorr


def boxCoeff (d : ℕ) (C M : ℝ) : ℝ :=
  5 + C + avgConstant d + exceptionCoeff d + 2 * π * M * C

/-- Lemma 3.2 for any of the assignments produced by concrete_boxes.
ConcreteBox also records the support condition on every weight. -/
theorem lemma32 {F : Polynomial ℤ} {d h : ℕ} {X C M : ℝ} {b : ℕ × ℕ}
    {a : Assignment} (hd : 2 ≤ d) (hx : 1 < X) (hl : 3 ≤ log X)
    (hB : 1 < boxB d X b)
    (hC : 1 ≤ C) (hh : (h : ℝ) ≤ boxB d X b ^ saving d)
    (hs : ((block (samples F d X) X b).card : ℝ) ≤ M * boxB d X b ^ d * boxY d X b)
    (hi : ConcreteBox d (boxB d X b) (boxY d X b) C h (block (samples F d X) X b) a) :
    let r := a.makeRow (block (samples F d X) X b) h
    ‖boxSum F d X b h - ∑ i ∈ range a.n, (r i).total (boxB d X b)‖ ≤
      boxCoeff d C M * boxB d X b ^ ((d : ℝ) - 0.48) * boxY d X b := by
  obtain ⟨_,_,_,hT,hbad,hφ,hm,hz,hdata⟩ := hi
  let s := block (samples F d X) X b
  let B := boxB d X b
  let Y := boxY d X b
  let T := a.kept s
  let r := a.makeRow s h
  let D := boxCoeff d C M
  have hb0 := zero_lt_one.trans hB
  have hy : 0 ≤ Y := le_trans (rpow_pos_of_pos (zero_lt_one.trans hx) _).le (le_max_right _ _)
  have herr : ‖boxSum F d X b h - ∑ i ∈ range a.n, (r i).total B‖ ≤
      D * B ^ ((d : ℝ) - 0.48) * Y := by
    rw [boxSum, ← sum_slots_of_injection T a.n r B a.assign hφ hm hz]
    refine (error_with_omissions hT
      (fun _ _ => (Complex.norm_exp_ofReal_mul_I _).le)
      (fun i hi => phaseData_bound hd hB.le hC hh (sample_floor hd hx hl (hT hi)).1
        (sample_floor hd hx hl (hT hi)).2 (hdata i hi))).trans ?_
    have hcard : (T.card : ℝ) ≤ M * B^d * Y := (Nat.cast_le.mpr (card_le_card hT)).trans hs
    refine (add_le_add hbad (mul_le_mul_of_nonneg_right hcard (by positivity))).trans ?_
    change C * B ^ ((d : ℝ) - 0.48) * Y + M * B ^ d * Y * (2 * π * (C / B ^ (0.48 : ℝ))) ≤ _
    have hle : C + 2 * π * M * C ≤ D := by
      unfold D boxCoeff
      linarith [avgConstant_nonneg d, exceptionCoeff_nonneg d]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle
      (rpow_pos_of_pos hb0 _).le) hy)
    rw [rpow_sub hb0, rpow_natCast]
    exact le_of_eq (by ring)
  exact herr

theorem concrete_box_bound {F : Polynomial ℤ} {d h : ℕ} {X C M : ℝ} {b : ℕ × ℕ}
    {a : Assignment}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hx : 1 < X) (hl : 3 ≤ log X)
    (hb : b ∈ boxes (samples F d X) X)
    (hlarge : (F.leadingCoeff.natAbs : ℝ) < X ^ lowerExp d)
    (hB : 1 < boxB d X b)
    (hbig : ((max (poleLimit d) F.leadingCoeff.natAbs : ℕ) : ℝ) <
      boxB d X b ^ (0.48 : ℝ))
    (hC : 1 ≤ C) (hM : 1 ≤ M) (hh : (h : ℝ) ≤ boxB d X b ^ saving d)
    (hs : ((block (samples F d X) X b).card : ℝ) ≤ M * boxB d X b ^ d * boxY d X b)
    (hi : ConcreteBox d (boxB d X b) (boxY d X b) C h (block (samples F d X) X b) a) :
    ‖boxSum F d X b h‖ ≤ (2 * (boxCoeff d C M)^4 + boxCoeff d C M) *
      boxB d X b ^ ((d:ℝ) - saving d) * boxY d X b := by
  have herr := lemma32 hd hx hl hB hC hh hs hi
  obtain ⟨_,hn,hr,_⟩ := hi
  let s := block (samples F d X) X b
  let B := boxB d X b
  let Y := boxY d X b
  let r := a.makeRow s h
  let D := boxCoeff d C M
  have hb0 := zero_lt_one.trans hB
  have hy : 0 ≤ Y := le_trans (rpow_pos_of_pos (zero_lt_one.trans hx) _).le (le_max_right _ _)
  have hc := zero_lt_one.trans_le hC
  have hm0 := zero_lt_one.trans_le hM
  have hDD : 5 + C + avgConstant d + exceptionCoeff d ≤ D :=
    le_add_of_nonneg_right (by positivity)
  have hCC : C ≤ D := by linarith [avgConstant_nonneg d, exceptionCoeff_nonneg d]
  have hsep : ‖boxSum F d X b h‖ ≤ (∑ i ∈ range a.n, ‖(r i).total B‖) +
      D * B ^ ((d : ℝ) - 0.48) * Y := by
    have ha := norm_add_le (∑ i ∈ range a.n, (r i).total B)
      (boxSum F d X b h - ∑ i ∈ range a.n, (r i).total B)
    rw [add_sub_cancel] at ha
    exact ha.trans (add_le_add (norm_sum_le _ _) herr)
  have hnum : ((range a.n).card : ℝ) ≤ D * B ^ ((d : ℝ) - 1) := by
    rw [card_range]
    exact hn.trans (mul_le_mul_of_nonneg_right hCC (by positivity))
  have hrow (l : ℕ) (hl' : l ∈ range a.n) : ‖(r l).total B‖ ≤
      2 * D^3 * B * Y / B ^ saving d := by
    obtain ⟨h₁,h₂⟩ := hr l hl'
    refine (actual_row_bound hd hdeg hx hl hb hlarge hC hB hbig h₁ h₂).trans ?_
    have := avgConstant_nonneg d
    have := exceptionCoeff_nonneg d
    gcongr
  refine (fourier_from_classes (range a.n) (fun i => ‖(r i).total B‖) (boxSum F d X b h)
    hB.le hy (hc.le.trans hCC) (saving_bounds d).2 hsep hnum hrow).trans_eq ?_
  rw [rpow_sub hb0, rpow_natCast]
  unfold D Y
  ring


/-- Lemma 2.2 on the clipped geometric grid. -/
theorem lemma22 {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) : Lemma22 F d := by
  obtain ⟨C,hC,hboxes⟩ := concrete_boxes hd hdeg hirr
  obtain ⟨M,hM,hcard⟩ := box_card_estimate hd hdeg
  have hpos : 0 < boxCoeff d C M := by
    have := avgConstant_nonneg d
    have := exceptionCoeff_nonneg d
    unfold boxCoeff
    positivity
  have hs := scale_pos_cast d
  have hδ := delta_pos d
  have hL : 0 < lowerExp d := by unfold lowerExp; positivity
  have hL' : 0 < 2 * lowerExp d := by positivity
  have hlim := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.48)).comp
    (tendsto_rpow_atTop hL')
  refine ⟨2 * (boxCoeff d C M)^4 + boxCoeff d C M, by positivity, ?_⟩
  filter_upwards [hboxes,hcard,eventually_gt_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop 3,
    (tendsto_rpow_atTop hL).eventually (eventually_gt_atTop (F.leadingCoeff.natAbs : ℝ)),
    hlim.eventually (eventually_gt_atTop ((max (poleLimit d) F.leadingCoeff.natAbs : ℕ) : ℝ))]
    with X hbox hcnt hx hl hlarge hb
  intro b hmem h hh hu
  obtain ⟨a,ha⟩ := hbox b hmem h hh hu
  have hfloor := boxB_floor hd hx b
  have hB := (one_lt_rpow hx hL').trans_le hfloor
  exact concrete_box_bound hd hdeg hx hl hmem hlarge hB
    (hb.trans_le (rpow_le_rpow (by positivity) hfloor (by norm_num))) hC hM hu (hcnt b hmem) ha

/-- Proposition 2.1, with the sum divided by X. -/
theorem proposition21 {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) : PairMean F d := by
  have hm := localMass_irreducible hd hirr
  have hr := rectangleError_of_mass hd hdeg hm (fourier_of_lemma22 hd (lemma22 hd hdeg hirr))
  exact limit_of_discrepancy (delta_pos d) hr hm

/-- The main theorem for all degrees and integer polynomials in the statement. -/
theorem main_unconditional : MainStatement :=
  fun _ _ hd hdeg hirr => main_of_means hd hdeg (proposition21 hd hdeg hirr)
    (smallMean_irreducible hd hdeg hirr)

end PrimeFactors
