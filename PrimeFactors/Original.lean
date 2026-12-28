import PrimeFactors.PhaseSharp
import PrimeFactors.BombieriWeil
import PrimeFactors.CitedBound

/-!
# The pointwise argument from the paper

For the fractions appearing in the proof, the complete sum estimate is
proved in BombieriWeil.lean. The final comparison with the broader cited
result is provided separately.
-/

noncomputable section
namespace PrimeFactors
open Finset Real Filter
open scoped ComplexConjugate

/-- Lemma 3.2. Use the sharper retained-phase estimate before adding
the discarded terms. The constructed rows retain the local descriptions. -/
theorem lemma32_pointwise {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    SeparationInput F d RationalData := by
  obtain ⟨C,A,hC,hA,hs⟩ := sharp_phase_error hd hdeg hirr
  have hCC : C ≤ C + A := le_add_of_nonneg_right hA.le
  refine ⟨C+A, hC.trans hCC, ?_⟩
  filter_upwards [hs,eventually_gt_atTop (1 : ℝ)] with X hh hx
  intro b hb h h₀ h₁
  obtain ⟨a,ha,he⟩ := hh b hb h h₀ h₁
  have hk := (kept_phase_rows ha).trans he
  obtain ⟨_,hn,hr,hT,hbad,_⟩ := ha
  let s := block (samples F d X) X b
  let B := boxB d X b
  let Y := boxY d X b
  have hb1 : 1 ≤ B := boxB_ge_one hd hx b
  have hb0 := zero_lt_one.trans_le hb1
  have hy : 0 ≤ Y := le_trans (rpow_pos_of_pos (zero_lt_one.trans hx) _).le (le_max_right _ _)
  refine ⟨a.n, a.makeRow s h, hn.trans (mul_le_mul_of_nonneg_right hCC
    (rpow_pos_of_pos hb0 _).le), ?_, ?_⟩
  · rw [boxSum, ← sum_sdiff hT, add_sub_assoc]
    refine (norm_add_le _ _).trans ((add_le_add (le_trans ?_ hbad) hk).trans ?_)
    · simpa [phase] using norm_sum_le_of_le (s \ a.kept s)
        (fun i _ => (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (↑h * location i))).le)
    · have hp : -(1/4) ≤ (d : ℝ) - 0.48 := by
        have h₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      rw [add_mul, add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hb1 hp) hA.le) hy)
  · intro i hi
    obtain ⟨hm',hn',ha',hv,hr',ht⟩ := (hr i hi).1
    have hY := mul_le_mul_of_nonneg_right hCC hy
    exact ⟨hm'.trans (div_le_div_of_nonneg_right hY (rpow_pos_of_pos hb0 _).le),
      hn'.trans hY, ha', hv, fun c hcl x hx' => (hr' c hcl x hx').trans hCC, ht⟩

theorem lemma33
    {p d : ℕ} {W : ℤ → ℂ} (hp : p.Prime) (hd : 2 ≤ d)
    (h : SplitFactor p d W) {H : ℕ} {qs : List ℕ}
    (hh : H < p) (hq : ∀ q ∈ qs, q.Prime ∧ p ≠ q)
    (hsize : (d - 1) * 2 ^ qs.length < p) (vs : List ℤ) (hv : ValidShifts H qs vs) :
    ‖∑ i ∈ range p, iterDiff vs W (i : ℤ)‖ ≤
      (2 * ((d : ℝ) - 1) * 2 ^ qs.length - 2) * sqrt p + 1 + d * (2 : ℝ) ^ qs.length :=
  lemma33_of_weil simplePoleWeil
    hp hd h hh hq hsize vs hv

theorem lemma34
    {d : ℕ} {B : ℝ} {f : ℤ → ℂ} (hd : 2 ≤ d) (hB : 1 < B)
    (hlarge : (((d-1) * 2 ^ (2 * (d * (d-1)) + 3) : ℕ) : ℝ) < B ^ (0.48 : ℝ))
    (h : RationalData d B f) :
    ‖∑ t ∈ correlationInterval B, f t‖ ≤
      decayConstant d (completeCoeff d) * B ^ (1 - 16 * (scale d : ℝ) * delta d) := by
  obtain ⟨p,P,W,rfl,hk,hlo,hhi,hf,hp,hq,hw⟩ := h
  obtain ⟨hW,hper⟩ := splitFactor_bounds hw
  have hb0 := zero_lt_one.trans hB
  have hh : shiftCount B < p := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    exact (Nat.floor_le (by positivity : 0 ≤ B ^ (0.1 : ℝ))).trans_lt
      ((rpow_lt_rpow_of_exponent_lt hB (by norm_num : (0.1 : ℝ) < 0.48)).trans_le hlo)
  have hs : (d-1) * 2 ^ (P.map Prod.fst).length < p := by
    rw [List.length_map]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)) ?_
    exact Nat.cast_lt (α := ℝ) |>.mp (hlarge.trans_le hlo)
  have hfull := lemma33 hp hd hw hh hq hs
  simp only [List.length_map] at hfull
  exact correlation_of_complete_bound P W hB.le hk hlo hhi hf hW hper hfull

private theorem pointwise_row {d : ℕ} {C B Y : ℝ} {r : Row}
    (hd : 2 ≤ d) (hB1 : 1 < B)
    (hlarge : (((d-1) * 2 ^ (2 * (d * (d-1)) + 3) : ℕ) : ℝ) < B ^ (0.48 : ℝ))
    (hb : 1 ≤ B) (hy : 0 ≤ Y) (hc : 1 ≤ C) (h : r.bounds d B Y C RationalData) :
    ‖r.total B‖ ≤ 2 * (commonBound d C)^3 * B * Y / B^(saving d) := by
  obtain ⟨hm,hn,hA,hV,hR,hlocal⟩ := h
  let D := decayConstant d (completeCoeff d)
  let T := D * B ^ (1 - 4 * saving d)
  have hD : 1 ≤ D := decayConstant_ge_one d (completeCoeff_nonneg d)
  have hC : 0 ≤ C := zero_le_one.trans hc
  have hB := zero_lt_one.trans_le hb
  have hT : 0 ≤ T := mul_nonneg (zero_le_one.trans hD) (by positivity)
  have hcorr (c) (hc' : c ∈ r.classes) (i) (hi : i ∈ r.indices c)
      (j) (hj : j ∈ r.indices c) (hne : i.1 ≠ j.1) :
      ‖∑ u ∈ correlationInterval B, r.V i u * conj (r.V j u)‖ ≤ T := by
    have hdec := lemma34 hd hB1 hlarge (hlocal c hc' i hi j hj hne)
    have he' : 4 * saving d = 16 * (scale d : ℝ) * delta d := by unfold saving; ring
    unfold T
    rw [he']
    exact hdec
  have hcl := residue_class_bound r.classes r.indices Prod.fst (correlationInterval B)
    r.A r.V C T (C*Y) hC hT hn hA hV hR hcorr
  have hlarge : 5 + C + D = commonBound d C := rfl
  have hcc : C ≤ commonBound d C := by linarith only [hlarge,hD]
  have hc5 : 5 ≤ commonBound d C := by linarith only [hlarge,hD,hC]
  have hdd : D ≤ commonBound d C := by linarith only [hlarge,hC]
  refine (norm_sum_le _ _).trans (hcl.trans ?_)
  apply residue_class_saving (by positivity) hC hT hb hy (hc.trans hcc)
    (saving_bounds d).1.le (saving_bounds d).2
  · exact (correlationInterval_card hb).trans (mul_le_mul_of_nonneg_right hc5 hB.le)
  · exact hm.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcc hy) (by positivity))
  · exact mul_le_mul_of_nonneg_right hcc hy
  · exact hcc
  · exact mul_le_mul_of_nonneg_right hdd (by positivity)

private theorem pointwise_box {d : ℕ} {C B Y : ℝ} {S : ℂ}
    (hd : 2 ≤ d) (hB1 : 1 < B)
    (hlarge : (((d-1) * 2 ^ (2 * (d * (d-1)) + 3) : ℕ) : ℝ) < B ^ (0.48 : ℝ))
    (hb : 1 ≤ B) (hy : 0 ≤ Y) (hc : 1 ≤ C) (hs : Separated d B Y C S RationalData) :
    ‖S‖ ≤ (2 * (commonBound d C)^4 + commonBound d C) *
      B ^ ((d : ℝ) - saving d) * Y := by
  obtain ⟨n,r,hn,he,hrow⟩ := hs
  have hB := zero_lt_one.trans_le hb
  have hcc : C ≤ commonBound d C := by
    unfold commonBound
    linarith [decayConstant_ge_one d (completeCoeff_nonneg d)]
  have hnum : ((range n).card : ℝ) ≤ commonBound d C * B ^ ((d : ℝ) - 1) := by
    rw [card_range]
    exact hn.trans (mul_le_mul_of_nonneg_right hcc (by positivity))
  have hsep : ‖S‖ ≤ (∑ i ∈ range n, ‖(r i).total B‖) +
      commonBound d C * B ^ ((d : ℝ) - 0.48) * Y := by
    have ha := norm_add_le (∑ i ∈ range n, (r i).total B)
      (S - ∑ i ∈ range n, (r i).total B)
    rw [add_sub_cancel] at ha
    exact ha.trans (add_le_add (norm_sum_le _ _)
      (he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc (by positivity)) hy)))
  refine (fourier_from_classes (range n) (fun i => ‖(r i).total B‖) S
    hb hy (zero_le_one.trans (hc.trans hcc)) (saving_bounds d).2 hsep hnum
    (fun i hi => pointwise_row hd hB1 hlarge hb hy hc (hrow i hi))).trans_eq ?_
  rw [rpow_sub hB, rpow_natCast]
  ring

theorem lemma22_pointwise {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    Lemma22 F d := by
  obtain ⟨C,hC,hs⟩ := lemma32_pointwise hd hdeg hirr
  have hc : 0 < commonBound d C := by
    unfold commonBound
    linarith [decayConstant_ge_one d (completeCoeff_nonneg d)]
  have hspos := scale_pos_cast d
  have hδ := delta_pos d
  have hL : 0 < 2 * lowerExp d := by unfold lowerExp; positivity
  have hlim := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.48)).comp (tendsto_rpow_atTop hL)
  refine ⟨2 * (commonBound d C)^4 + commonBound d C, by positivity, ?_⟩
  filter_upwards [hs,eventually_gt_atTop (1 : ℝ), hlim.eventually
    (eventually_gt_atTop ((((d-1) * 2 ^ (2 * (d * (d-1)) + 3) : ℕ) : ℝ)))] with X hx hX hbig
  intro b hb j hj hfreq
  have hfloor := boxB_floor hd hX b
  have hB := (one_lt_rpow hX hL).trans_le hfloor
  have hlarge := hbig.trans_le (rpow_le_rpow (by positivity) hfloor (by norm_num))
  have hY : 0 ≤ boxY d X b :=
    le_trans (rpow_pos_of_pos (zero_lt_one.trans hX) _).le (le_max_right _ _)
  exact pointwise_box hd hB hlarge hB.le hY hC (hx b hb j hj hfreq)

/-- A comparison with the citation in §3. -/
theorem lemma33_of_citation (Hbw : EichenauerNiederreiterLemma1)
    {p d : ℕ} {W : ℤ → ℂ} (hp : p.Prime) (hd : 2 ≤ d)
    (h : SplitFactor p d W) {H : ℕ} {qs : List ℕ}
    (hh : H < p) (hq : ∀ q ∈ qs, q.Prime ∧ p ≠ q)
    (hsize : (d - 1) * 2 ^ qs.length < p) (vs : List ℤ) (hv : ValidShifts H qs vs) :
    ‖∑ i ∈ range p, iterDiff vs W (i : ℤ)‖ ≤
      (2 * ((d : ℝ) - 1) * 2 ^ qs.length - 2) * sqrt p + 1 + d * (2 : ℝ) ^ qs.length :=
  lemma33_of_weil (simplePoleWeil_of_polynomialFraction (fraction_of_cited_bound Hbw))
    hp hd h hh hq hsize vs hv

theorem lemma34_of_citation (Hbw : EichenauerNiederreiterLemma1)
    {d : ℕ} {B : ℝ} {f : ℤ → ℂ} (hd : 2 ≤ d) (hB : 1 < B)
    (hlarge : (((d-1) * 2 ^ (2 * (d * (d-1)) + 3) : ℕ) : ℝ) < B ^ (0.48 : ℝ))
    (h : RationalData d B f) :
    ‖∑ t ∈ correlationInterval B, f t‖ ≤
      decayConstant d (completeCoeff d) * B ^ (1 - 16 * (scale d : ℝ) * delta d) := by
  obtain ⟨p,P,W,rfl,hk,hlo,hhi,hf,hw,hper,hfull⟩ :=
    completeData_of_rational (simplePoleWeil_of_polynomialFraction (fraction_of_cited_bound Hbw))
      hd hB hlarge h
  exact correlation_of_complete_bound P W hB.le hk hlo hhi hf hw hper hfull

theorem main_of_cited_bound (h : EichenauerNiederreiterLemma1) : MainStatement :=
  main_of_weil (fraction_of_cited_bound h)

end PrimeFactors
