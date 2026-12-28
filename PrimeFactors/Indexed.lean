import PrimeFactors.Assembly
import PrimeFactors.SamplePhase
import PrimeFactors.Slots
import PrimeFactors.BoxFloor
import PrimeFactors.BoxCard

/-! Summing the congruence-based phase errors over the occupied boxes.
The index assignment and the bound for discarded samples are hypotheses. -/
noncomputable section
namespace PrimeFactors
open Real Finset Filter

/-- Structural data before the aggregation in Lemma 3.2. For a retained
sample the input gives the modular phase formulas, with no exponential
sum estimates. Discarded samples are controlled by their cardinality. -/
def IndexedBox (d : ℕ) (B Y C : ℝ) (h : ℕ) (s : Finset Sample) : Prop :=
  ∃ (n : ℕ) (r : ℕ → Row) (T : Finset Sample) (φ : Sample → Slot),
    (n : ℝ) ≤ C * B ^ ((d : ℝ) - 1) ∧
    (∀ i ∈ range n, (r i).bounds d B Y C RationalData) ∧
    T ⊆ s ∧ ((s \ T).card : ℝ) ≤ C * B ^ ((d : ℝ) - 0.48) * Y ∧
    Set.InjOn φ ↑T ∧ (∀ a ∈ T, φ a ∈ slots n r B) ∧
    (∀ x ∈ slots n r B, x ∉ T.image φ → slotValue r x = 0) ∧
    (∀ i ∈ T, PhaseData d B C h i (slotValue r (φ i)))

def IndexInput (F : Polynomial ℤ) (d : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ b ∈ boxes (samples F d X) X,
    ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ boxB d X b ^ saving d →
      IndexedBox d (boxB d X b) (boxY d X b) C h (block (samples F d X) X b)

/-- The retained terms and the discarded terms enter the two errors
separately. -/
theorem error_with_omissions {ι : Type} [DecidableEq ι] {s T : Finset ι}
    {f g : ι → ℂ} {E : ℝ} (h : T ⊆ s) (hb : ∀ i ∈ s, ‖f i‖ ≤ 1)
    (he : ∀ i ∈ T, ‖f i - g i‖ ≤ E) :
    ‖(∑ i ∈ s, f i) - ∑ i ∈ T, g i‖ ≤ ((s \ T).card : ℝ) + T.card * E := by
  rw [← sum_sdiff h, add_sub_assoc, ← sum_sub_distrib]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa using norm_sum_le_of_le (s \ T) (fun i hi => hb i (mem_sdiff.mp hi).1)
  · simpa using norm_sum_le_of_le T he

theorem separate_indexed {F : Polynomial ℤ} {d h : ℕ} {X C M : ℝ} {b : ℕ × ℕ}
    (hd : 2 ≤ d) (hx : 1 < X) (hl : 3 ≤ log X) (hC : 1 ≤ C) (hM : 1 ≤ M)
    (hh : (h : ℝ) ≤ boxB d X b ^ saving d)
    (hs : ((block (samples F d X) X b).card : ℝ) ≤ M * boxB d X b ^ d * boxY d X b)
    (hi : IndexedBox d (boxB d X b) (boxY d X b) C h (block (samples F d X) X b)) :
    Separated d (boxB d X b) (boxY d X b) (C + 2 * π * M * C) (boxSum F d X b h) RationalData := by
  obtain ⟨n,r,T,φ,hn,hr,hT,hbad,hφ,hm,hz,hdata⟩ := hi
  let B := boxB d X b
  let Y := boxY d X b
  have hb : 1 ≤ B := boxB_ge_one hd hx b
  have hb0 := zero_lt_one.trans_le hb
  have hx0 := zero_lt_one.trans hx
  have hy : 0 ≤ Y := le_trans (rpow_pos_of_pos hx0 _).le (le_max_right _ _)
  have hc := zero_lt_one.trans_le hC
  have hm0 := zero_lt_one.trans_le hM
  have hCC : C ≤ C + 2 * π * M * C := le_add_of_nonneg_right (by positivity)
  refine ⟨n,r,hn.trans (mul_le_mul_of_nonneg_right hCC (rpow_pos_of_pos hb0 _).le),?_,?_⟩
  · rw [boxSum, ← sum_slots_of_injection T n r B φ hφ hm hz]
    refine (error_with_omissions hT
      (fun _ _ => (Complex.norm_exp_ofReal_mul_I _).le)
      (fun i hi => phaseData_bound hd hb hC hh (sample_floor hd hx hl (hT hi)).1
        (sample_floor hd hx hl (hT hi)).2 (hdata i hi))).trans ?_
    have hcard : (T.card : ℝ) ≤ M * B^d * Y := (Nat.cast_le.mpr (card_le_card hT)).trans hs
    refine (add_le_add hbad (mul_le_mul_of_nonneg_right hcard (by positivity))).trans_eq ?_
    change C * B ^ ((d : ℝ) - 0.48) * Y + M * B ^ d * Y * (2 * π * (C / B ^ (0.48 : ℝ))) =
      (C + 2 * π * M * C) * B ^ ((d : ℝ) - 0.48) * Y
    rw [rpow_sub hb0, rpow_natCast]
    ring
  · intro i hi
    obtain ⟨hm',hn',ha,hv,hr',ht⟩ := hr i hi
    have hY := mul_le_mul_of_nonneg_right hCC hy
    exact ⟨hm'.trans (div_le_div_of_nonneg_right hY (rpow_pos_of_pos hb0 _).le),
      hn'.trans hY, ha, hv, fun c hcl a ha' => (hr' c hcl a ha').trans hCC, ht⟩

theorem separation_of_index {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d)
    (hdeg : F.natDegree = d) (hi : IndexInput F d) : SeparationInput F d RationalData := by
  obtain ⟨C,hC,hi⟩ := hi
  obtain ⟨M,hM,hcard⟩ := box_card_estimate hd hdeg
  have hC0 := zero_lt_one.trans_le hC
  have hM0 := zero_lt_one.trans_le hM
  refine ⟨C + 2 * π * M * C, hC.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  filter_upwards [hi,hcard,eventually_gt_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop 3]
    with X hi' hc hx hl
  intro b hb h hh₀ hh
  exact separate_indexed hd hx hl hC hM hh (hc b hb) (hi' b hb h hh₀ hh)

theorem main_from_index {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hprime : PrimeRootEstimate F) (hi : IndexInput F d)
    (bw : SimplePoleWeil) : PositiveProportion F d :=
  main_from_rational hd hdeg hirr hprime (separation_of_index hd hdeg hi) bw

theorem main_from_index_inputs
    (primeRoots : ∀ (d : ℕ) (F : Polynomial ℤ), 2 ≤ d → F.natDegree = d →
      Irreducible (F.map (Int.castRingHom ℚ)) → PrimeRootEstimate F)
    (index : ∀ (d : ℕ) (F : Polynomial ℤ), 2 ≤ d → F.natDegree = d →
      Irreducible (F.map (Int.castRingHom ℚ)) → IndexInput F d)
    (bw : SimplePoleWeil) : MainStatement := by
  intro d F hd hdeg hirr
  exact main_from_index hd hdeg hirr (primeRoots d F hd hdeg hirr) (index d F hd hdeg hirr) bw

end PrimeFactors
