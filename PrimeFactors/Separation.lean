import PrimeFactors.Scales
import PrimeFactors.Correlation
import PrimeFactors.Decay

/-! The two remaining analytic inputs can be examined further. This file
deduces Lemma 2.2 from a finite separation as in §3 together with complete
correlation bounds. It does not construct the data from an arbitrary F. -/

noncomputable section
namespace PrimeFactors
open Real Finset Filter
open scoped ComplexConjugate

/-- One row for fixed (u,j). Within each residue class, indices are (Q,r). -/
structure Row where
  classes : Finset ℕ
  indices : ℕ → Finset (ℕ × ℕ)
  A : ℕ → ℤ → ℂ
  V : (ℕ × ℕ) → ℤ → ℂ

def Row.total (r : Row) (B : ℝ) : ℂ :=
  ∑ c ∈ r.classes, ∑ t ∈ correlationInterval B, r.A c t * ∑ i ∈ r.indices c, r.V i t

/-- The local structural information and the complete sum estimate that
are required for a pair of different moduli. -/
def CompleteData (d : ℕ) (B : ℝ) (f : ℤ → ℂ) : Prop :=
  ∃ (p : ℕ) (P : List PeriodFactor) (W : ℤ → ℂ),
    f = withFactors P W ∧ P.length ≤ 2 * (d * (d - 1)) + 3 ∧
    B ^ (0.48 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ B ^ (0.52 : ℝ) ∧
    (∀ e ∈ P, (e.1 : ℝ) ≤ B ^ (0.52 : ℝ) ∧
      (∀ t, ‖e.2 t‖ ≤ 1) ∧ Function.Periodic e.2 (e.1 : ℤ)) ∧
    (∀ t, ‖W t‖ ≤ 1) ∧ Function.Periodic W (p : ℤ) ∧
    ∀ vs, ValidShifts (shiftCount B) (P.map Prod.fst) vs →
      ‖∑ i ∈ range p, iterDiff vs W (i : ℤ)‖ ≤
        (2 * ((d : ℝ) - 1) * 2 ^ P.length - 2) * sqrt p + 1 + d * (2 : ℝ) ^ P.length

abbrev LocalCondition := ℕ → ℝ → (ℤ → ℂ) → Prop

def Row.bounds (r : Row) (d : ℕ) (B Y C : ℝ) (D : LocalCondition := CompleteData) : Prop :=
  (r.classes.card : ℝ) ≤ C * Y / B ^ (1/2 : ℝ) ∧
  (∑ c ∈ r.classes, ((r.indices c).card : ℝ)) ≤ C * Y ∧
  (∀ c ∈ r.classes, ∀ t ∈ correlationInterval B, ‖r.A c t‖ ≤ 1) ∧
  (∀ c ∈ r.classes, ∀ i ∈ r.indices c, ∀ t ∈ correlationInterval B, ‖r.V i t‖ ≤ 1) ∧
  (∀ c ∈ r.classes, ∀ i ∈ r.indices c,
    (((r.indices c).filter (fun j => j.1 = i.1)).card : ℝ) ≤ C) ∧
  (∀ c ∈ r.classes, ∀ i ∈ r.indices c, ∀ j ∈ r.indices c, i.1 ≠ j.1 →
    D d B (fun t => r.V i t * conj (r.V j t)))

/-- Finite decomposition with uniform estimates. The error here includes
the bad moduli and the discarded archimedean phase from Lemma 3.2. -/
def Separated (d : ℕ) (B Y C : ℝ) (S : ℂ) (D : LocalCondition := CompleteData) : Prop :=
  ∃ (n : ℕ) (r : ℕ → Row),
    (n : ℝ) ≤ C * B ^ ((d : ℝ) - 1) ∧
    ‖S - ∑ i ∈ range n, (r i).total B‖ ≤ C * B ^ ((d : ℝ) - 0.48) * Y ∧
    ∀ i ∈ range n, (r i).bounds d B Y C D

def commonBound (d : ℕ) (C : ℝ) : ℝ := 5 + C + decayConstant d (completeCoeff d)

theorem row_bound {d : ℕ} {C B Y : ℝ} {r : Row}
    (hb : 1 ≤ B) (hy : 0 ≤ Y) (hc : 1 ≤ C) (h : r.bounds d B Y C) :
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
    obtain ⟨p,P,W,he,hk,hlo,hhi,hf,hw,hper,hfull⟩ := hlocal c hc' i hi j hj hne
    have hdec := correlation_of_complete_bound P W hb hk hlo hhi hf hw hper hfull
    rw [← he] at hdec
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

theorem separated_bound {d : ℕ} {C B Y : ℝ} {S : ℂ}
    (hb : 1 ≤ B) (hy : 0 ≤ Y) (hc : 1 ≤ C) (hs : Separated d B Y C S) :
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
    (fun i hi => row_bound hb hy hc (hrow i hi))).trans_eq ?_
  rw [rpow_sub hB, rpow_natCast]
  ring

/-- What remains to exhibit, uniformly in the rectangle and frequency.
The default condition includes the terminal complete-sum bounds in CompleteData. -/
def SeparationInput (F : Polynomial ℤ) (d : ℕ) (D : LocalCondition := CompleteData) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ b ∈ boxes (samples F d X) X,
    ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ boxB d X b ^ saving d →
      Separated d (boxB d X b) (boxY d X b) C (boxSum F d X b h) D

theorem lemma22_of_separation {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hs : SeparationInput F d) : Lemma22 F d := by
  obtain ⟨C,hC,hs⟩ := hs
  have hc : 0 < commonBound d C := by
    unfold commonBound
    linarith [decayConstant_ge_one d (completeCoeff_nonneg d)]
  refine ⟨2 * (commonBound d C)^4 + commonBound d C, by positivity, ?_⟩
  filter_upwards [hs,eventually_gt_atTop (1 : ℝ)] with X hh hx
  intro b hb h h₀ h₁
  have hY : 0 ≤ boxY d X b :=
    le_trans (rpow_pos_of_pos (zero_lt_one.trans hx) _).le (le_max_right _ _)
  exact separated_bound (boxB_ge_one hd hx b) hY hC (hh b hb h h₀ h₁)

theorem main_from_separation {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hprime : PrimeRootEstimate F) (hs : SeparationInput F d) :
    PositiveProportion F d :=
  main_from_lemma22 hd hdeg hirr hprime (lemma22_of_separation hd hs)

end PrimeFactors
