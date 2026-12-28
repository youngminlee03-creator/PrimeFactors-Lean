import PrimeFactors.Rational
import PrimeFactors.Separation

/-! Theorem 1.1 with the complete-sum assumption replaced by an
algebraic description of the local factors and SimplePoleWeil. -/
noncomputable section
namespace PrimeFactors
open Real Filter

/-- Structural data for a pair of distinct moduli. This condition
contains no estimate on a complete exponential sum. -/
def RationalData (d : ℕ) (B : ℝ) (f : ℤ → ℂ) : Prop :=
  ∃ (p : ℕ) (P : List PeriodFactor) (W : ℤ → ℂ),
    f = withFactors P W ∧ P.length ≤ 2 * (d * (d - 1)) + 3 ∧
    B ^ (0.48 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ B ^ (0.52 : ℝ) ∧
    (∀ e ∈ P, (e.1 : ℝ) ≤ B ^ (0.52 : ℝ) ∧
      (∀ t, ‖e.2 t‖ ≤ 1) ∧ Function.Periodic e.2 (e.1 : ℤ)) ∧
    p.Prime ∧ (∀ q ∈ P.map Prod.fst, q.Prime ∧ p ≠ q) ∧ SplitFactor p d W

theorem completeData_of_rational (bw : SimplePoleWeil) {d : ℕ} (hd : 2 ≤ d)
    {B : ℝ} (hb : 1 < B)
    (hlarge : (((d-1) * 2 ^ (2 * (d * (d-1)) + 3) : ℕ) : ℝ) < B ^ (0.48 : ℝ))
    {f : ℤ → ℂ} (h : RationalData d B f) : CompleteData d B f := by
  obtain ⟨p,P,W,he,hk,hlo,hhi,hf,hp,hq,hw⟩ := h
  obtain ⟨hW,hper⟩ := splitFactor_bounds hw
  have hb0 := zero_lt_one.trans hb
  have hh : shiftCount B < p := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    exact (Nat.floor_le (by positivity : 0 ≤ B ^ (0.1 : ℝ))).trans_lt
      ((rpow_lt_rpow_of_exponent_lt hb (by norm_num : (0.1 : ℝ) < 0.48)).trans_le hlo)
  have hs : (d-1) * 2 ^ (P.map Prod.fst).length < p := by
    rw [List.length_map]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)) ?_
    exact Nat.cast_lt (α := ℝ) |>.mp (hlarge.trans_le hlo)
  refine ⟨p,P,W,he,hk,hlo,hhi,hf,hW,hper,?_⟩
  simpa only [List.length_map] using lemma33_of_weil bw hp hd hw hh hq hs

/-- The size restrictions in Lemma 3.3 hold eventually in every box,
with a threshold depending on the degree but independent of the box. -/
theorem separation_of_rational (bw : SimplePoleWeil) {F : Polynomial ℤ}
    {d : ℕ} (hd : 2 ≤ d) (h : SeparationInput F d RationalData) : SeparationInput F d := by
  obtain ⟨C,hC,hs⟩ := h
  have hspos := scale_pos_cast d
  have hδ := delta_pos d
  have hL : 0 < 2 * lowerExp d := by unfold lowerExp; positivity
  have hlim := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.48)).comp (tendsto_rpow_atTop hL)
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,eventually_gt_atTop (1 : ℝ), hlim.eventually
    (eventually_gt_atTop ((((d-1) * 2 ^ (2 * (d * (d-1)) + 3) : ℕ) : ℝ)))] with X hx hX hbig
  intro b hb j hj hfreq
  have hfloor := boxB_floor hd hX b
  have hB := (one_lt_rpow hX hL).trans_le hfloor
  have hlarge := hbig.trans_le (rpow_le_rpow (by positivity) hfloor (by norm_num))
  obtain ⟨n,r,hn,he,hr⟩ := hx b hb j hj hfreq
  refine ⟨n,r,hn,he,?_⟩
  intro i hi
  obtain ⟨hm,hn',ha,hv,hr',hlocal⟩ := hr i hi
  exact ⟨hm,hn',ha,hv,hr',fun c hc x hx' y hy hne =>
    completeData_of_rational bw hd hB hlarge (hlocal c hc x hx' y hy hne)⟩

theorem main_from_rational {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hprime : PrimeRootEstimate F) (hs : SeparationInput F d RationalData)
    (bw : SimplePoleWeil) : PositiveProportion F d :=
  main_from_separation hd hdeg hirr hprime (separation_of_rational bw hd hs)

theorem main_from_three_inputs
    (primeRoots : ∀ (d : ℕ) (F : Polynomial ℤ), 2 ≤ d → F.natDegree = d →
      Irreducible (F.map (Int.castRingHom ℚ)) → PrimeRootEstimate F)
    (separation : ∀ (d : ℕ) (F : Polynomial ℤ), 2 ≤ d → F.natDegree = d →
      Irreducible (F.map (Int.castRingHom ℚ)) → SeparationInput F d RationalData)
    (bw : SimplePoleWeil) : MainStatement := by
  intro d F hd hdeg hirr
  exact main_from_rational hd hdeg hirr (primeRoots d F hd hdeg hirr)
    (separation d F hd hdeg hirr) bw

end PrimeFactors
