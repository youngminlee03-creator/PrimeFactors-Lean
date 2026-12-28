import PrimeFactors.Construct
import PrimeFactors.BoxCard
import PrimeFactors.BoxScales
import PrimeFactors.SamplePhase

/-!
# The retained part of Lemma 3.2

Keep the extra half power in the lower bound on Q when the small CRT
phase is removed. The sum of absolute errors on the retained samples
is bounded by a constant times B^(-1/4) Y, before the discarded samples
are estimated.
-/

noncomputable section
namespace PrimeFactors
open Filter Real Finset

private theorem qCoord_floor {F : Polynomial ℤ} {d : ℕ} {X : ℝ} {b : ℕ × ℕ} {i : Sample}
    (hd : 2 ≤ d) (hx : 1 < X) (hl : 3 ≤ log X)
    (hi : i ∈ block (samples F d X) X b) :
    boxY d X b ≤ qCoord i := by
  obtain ⟨hs, rfl⟩ := mem_filter.mp hi
  have ht := mem_sample_tuple hs
  obtain ⟨_, hqs, hc⟩ := mem_tuples.mp ht
  refine max_le (bucket_mem hl (tuple_bounds hd hx ht).2.1).1 ?_
  rw [mul_comm, rpow_mul_natCast (zero_lt_one.trans hx).le, ← hc,
    ← prod_const, qCoord, Nat.cast_prod]
  exact prod_le_prod (fun _ _ => by positivity) (fun p hp => (hqs p hp).2.1)

/-- Pointwise CRT error with the full exponent from §3. -/
theorem phaseData_sharp {d : ℕ} {B C : ℝ} {h : ℕ} {i : Sample} {z : ℂ}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hh : (h : ℝ) ≤ B ^ saving d)
    (hp : B ^ d ≤ pCoord i) (hq : B ^ (((width d : ℝ)-2)/2 + 1/2) ≤ qCoord i)
    (hdata : PhaseData d B C h i z) :
    ‖phase ((h : ℝ) * location i) - z‖ ≤
      2 * π * C * B ^ (saving d - (d : ℝ) - 1/2) := by
  obtain ⟨b,j,s,G,r,m,u,v,hb,hbp,hbQ,hpQ,hjQ,hm,hs,hνp,hνQ,hu,hv,hG,rfl⟩ := hdata
  have hB0 := zero_lt_one.trans_le hB
  have hC0 := zero_lt_one.trans_le hC
  have hp' := (pow_pos hB0 d).trans_le hp
  have hq' := (rpow_pos_of_pos hB0 _).trans_le hq
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 := zero_lt_one.trans_le hbr
  have hpn : (i.1.1 : ℤ) ≠ 0 := by unfold pCoord at hp'; exact_mod_cast hp'.ne'
  have hqn : ((∏ q ∈ i.1.2, q : ℕ) : ℤ) ≠ 0 := by unfold qCoord at hq'; exact_mod_cast hq'.ne'
  have he := phase_split_error (by omega : b ≠ 0) hpn hqn hbp hbQ hpQ hjQ hm hs hνp hνQ hu hv
  simp only [Int.cast_natCast] at he
  rw [location, mCoord, modulus, Nat.cast_mul, ← mul_div_assoc, mul_assoc (2 * π)]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change |(h : ℝ) * G / ((b : ℝ) * pCoord i * qCoord i)| ≤ _
  rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg h),
    abs_of_pos (by positivity : 0 < (b : ℝ) * pCoord i * qCoord i),
    div_le_iff₀ (by positivity)]
  refine (mul_le_mul hh hG (abs_nonneg _) (by positivity)).trans ?_
  have hlower := mul_le_mul (hp.trans (le_mul_of_one_le_left hp'.le hbr)) hq
    (rpow_pos_of_pos hB0 _).le (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlower (by positivity))
  rw [← rpow_natCast, ← rpow_add hB0, mul_assoc C, ← rpow_add hB0,
    mul_left_comm _ C, ← rpow_add hB0]
  exact le_of_eq (by ring_nf)

/-- Sum of the individual absolute errors, restricted to the samples
for which the norm parametrization is coprime to the modulus. -/
def keptPhaseError (s : Finset Sample) (a : Assignment) (h : ℕ) : ℝ :=
  ∑ i ∈ a.kept s, ‖phase (h * location i) - slotValue (a.makeRow s h) (a.assign i)‖

theorem kept_phase_bound {F : Polynomial ℤ} {d h : ℕ} {X C M : ℝ} {b : ℕ × ℕ}
    {a : Assignment} (hd : 2 ≤ d) (hx : 1 < X) (hl : 3 ≤ log X)
    (hb : b ∈ boxes (samples F d X) X)
    (hC : 1 ≤ C) (hM : 1 ≤ M) (hh : (h : ℝ) ≤ boxB d X b ^ saving d)
    (hs : ((block (samples F d X) X b).card : ℝ) ≤ M * boxB d X b ^ d * boxY d X b)
    (hi : ConcreteBox d (boxB d X b) (boxY d X b) C h (block (samples F d X) X b) a) :
    keptPhaseError (block (samples F d X) X b) a h ≤
      2 * π * C * M * boxB d X b ^ (-(1/4) : ℝ) * boxY d X b := by
  obtain ⟨_,_,_,hT,_,_,_,_,hdata⟩ := hi
  let s := block (samples F d X) X b
  let B := boxB d X b
  let Y := boxY d X b
  have hB : 1 ≤ B := boxB_ge_one hd hx b
  have hB0 := zero_lt_one.trans_le hB
  have hC0 := zero_lt_one.trans_le hC
  have hM0 := zero_lt_one.trans_le hM
  have hY : B ^ (((width d : ℝ)-2)/2 + 1/2) ≤ Y := boxY_lower hd hx hl hb
  have hy := (rpow_pos_of_pos hB0 _).trans_le hY
  have hcard : ((a.kept s).card : ℝ) ≤ M * B^d * Y :=
    (Nat.cast_le.mpr (card_le_card hT)).trans hs
  unfold keptPhaseError
  refine le_trans (sum_le_sum fun i hi' => phaseData_sharp hB hC hh
    (sample_floor hd hx hl (hT hi')).1 (hY.trans (qCoord_floor hd hx hl (hT hi'))) (hdata i hi')) ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
  calc
    _ = 2 * π * C * M * B ^ (saving d - 1/2) * Y := by
      rw [← rpow_natCast B d, show saving d - 1/2 =
        (d : ℝ) + (saving d - (d : ℝ) - 1/2) by ring, rpow_add hB0]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hB (by linarith [(saving_bounds d).2])) (by positivity)) hy.le

theorem kept_phase_rows {d h : ℕ} {B Y C : ℝ} {s : Finset Sample} {a : Assignment}
    (hi : ConcreteBox d B Y C h s a) :
    ‖(∑ i ∈ a.kept s, phase (h * location i)) -
      ∑ l ∈ range a.n, (a.makeRow s h l).total B‖ ≤ keptPhaseError s a h := by
  obtain ⟨_,_,_,_,_,hφ,hm,hz,_⟩ := hi
  rw [← sum_slots_of_injection (a.kept s) a.n (a.makeRow s h) B a.assign hφ hm hz,
    ← sum_sub_distrib]
  exact norm_sum_le _ _

/-- Uniform version of the retained-sample error in Lemma 3.2, including
the construction of the rows and of the retained set. -/
theorem sharp_phase_error {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    ∃ C A : ℝ, 1 ≤ C ∧ 0 < A ∧ ∀ᶠ X : ℝ in atTop, ∀ b ∈ boxes (samples F d X) X,
      ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ boxB d X b ^ saving d →
        ∃ a, ConcreteBox d (boxB d X b) (boxY d X b) C h (block (samples F d X) X b) a ∧
          keptPhaseError (block (samples F d X) X b) a h ≤
            A * boxB d X b ^ (-(1/4) : ℝ) * boxY d X b := by
  obtain ⟨C,hC,hboxes⟩ := concrete_boxes hd hdeg hirr
  obtain ⟨M,hM,hcard⟩ := box_card_estimate hd hdeg
  have hc := zero_lt_one.trans_le hC
  have hm := zero_lt_one.trans_le hM
  refine ⟨C, 2 * π * C * M, hC, by positivity, ?_⟩
  filter_upwards [hboxes, hcard, eventually_gt_atTop (1 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop 3] with X hbox hs hx hl
  intro b hb h hh hu
  obtain ⟨a,ha⟩ := hbox b hb h hh hu
  exact ⟨a, ha, kept_phase_bound hd hx hl hb hC hM hu (hs b hb) ha⟩

end PrimeFactors
