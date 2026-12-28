import PrimeFactors.ErdosTuran
import PrimeFactors.Original

/-! The discrepancy calculation of §4, with the pointwise power saving
of the manuscript for every occupied rectangle. -/

noncomputable section
namespace PrimeFactors
open Filter Finset Real

def etCoeff (d : ℕ) (A C : ℝ) :=
  264*C + 8 * (1 + 2 * upperExp d * saving d) * A

theorem etCoeff_pos {A C : ℝ} (d : ℕ) (hA : 0 < A) (hC : 1 ≤ C) : 0 < etCoeff d A C := by
  have hs := (saving_bounds d).1
  have hw := scale_pos_cast d
  have hδ := delta_pos d
  unfold etCoeff upperExp
  positivity

theorem sharp_fixed {F : Polynomial ℤ} {d : ℕ} {X A C : ℝ} {b : ℕ × ℕ}
    (hd : 2 ≤ d) (hx : 1 < X) (hl : 3 ≤ log X)
    (hb : b ∈ boxes (samples F d X) X) (hA : 0 < A) (hC : 1 ≤ C)
    (hcard : ((block (samples F d X) X b).card : ℝ) ≤ C * boxB d X b ^ d * boxY d X b)
    (hf : ∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ boxB d X b ^ saving d →
        ‖boxSum F d X b h‖ ≤ A * boxB d X b ^ ((d:ℝ) - saving d) * boxY d X b) :
    FixedIntervals (block (samples F d X) X b) location
      (etCoeff d A C * X ^ (1 - 6 * delta d) * log X) := by
  let s := block (samples F d X) X b
  let B := boxB d X b
  let Y := boxY d X b
  let H := ⌊B ^ saving d⌋₊
  let T := B ^ d * Y / (B ^ saving d)
  have hlo : 1 ≤ B := boxB_ge_one hd hx b
  have hB := zero_lt_one.trans_le hlo
  have hy : 0 ≤ Y := le_trans (rpow_pos_of_pos (zero_lt_one.trans hx) _).le (le_max_right _ _)
  have hT : 0 ≤ T := by unfold T; positivity
  have hs := (saving_bounds d).1
  have hH : 1 ≤ H := Nat.floor_pos.mpr (one_le_rpow hlo hs.le)
  have hHp : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hHu : (H:ℝ) ≤ B ^ saving d := Nat.floor_le (by positivity)
  have hHl : B ^ saving d / 2 ≤ (H:ℝ) := by
    unfold H at *
    linarith [Nat.lt_floor_add_one (B ^ saving d)]
  have hsub : s ⊆ samples F d X := filter_subset _ _
  obtain ⟨L,hL,hg⟩ := sample_grid hsub H
  have hf' : FourierBound s location H (A*T) := by
    intro h hh hu
    refine (hf h hh ((Nat.cast_le.mpr hu).trans hHu)).trans_eq ?_
    unfold T B Y
    rw [rpow_sub hB, rpow_natCast]
    ring
  have hlog : 1 + log (H:ℝ) ≤ (1 + 2 * upperExp d * saving d) * log X := by
    have hupper := hHu.trans (rpow_le_rpow hB.le (boxB_upper hd hx hl hb) hs.le)
    have hh := log_le_log (zero_lt_one.trans_le hHp) hupper
    rw [log_rpow (by positivity), log_rpow (zero_lt_one.trans hx)] at hh
    linarith only [hl,hh]
  have hcard' : 132*(s.card:ℝ) / H ≤ 264*C*T*log X := by
    refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcard
      (show (0:ℝ) ≤ 132 by norm_num)) (by positivity) hHl).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ 264*C*T)
      (show 1 ≤ log X by linarith))
    unfold T B Y
    exact le_of_eq (by ring)
  intro a b' ha hab hb'
  have h := erdos_turan_uniform hH hL (fun i hi => location_bounds (hsub hi)) hg
    (mul_nonneg hA.le hT) hf' a b' ha hab hb'
  refine h.trans ((add_le_add hcard' (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hlog (mul_nonneg hA.le hT)) (by norm_num))).trans ?_)
  have hsize : T ≤ X ^ (1 - 6 * delta d) :=
    fourier_saving hx (boxB_floor hd hx b) (box_scale hd hx hl hb)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsize (etCoeff_pos d hA hC).le) (log_pos hx).le)
  unfold etCoeff
  exact le_of_eq (by ring)


theorem sharp_block {d : ℕ} {X D U : ℝ} {F : Polynomial ℤ} {s : Finset Sample}
    (hx : 1 < X) (hl : 3 ≤ log X) (hu : 2*X < U) (hs : s ⊆ samples F d X)
    (hb : ∀ i ∈ s, U ≤ mCoord i ∧ mCoord i ≤ binRatio X ^ 2 * U)
    (hfix : FixedIntervals s location (D * X ^ (1 - 6 * delta d) * log X)) :
    |sampleCount s X - sampleMass s| ≤
      6 * sampleMass s / log X + D * (log X / X ^ (6 * delta d)) := by
  have hx0 := zero_lt_one.trans hx
  have h := rectangle_interval_bound s location mCoord hx hl hu hb hfix
  have he : (s.filter fun i => X / mCoord i < location i ∧
      location i ≤ 2 * (X / mCoord i)) =
      (s.filter fun i => X < (i.2 : ℝ) ∧ (i.2 : ℝ) ≤ 2*X) := by
    refine filter_congr fun i hi => ?_
    have hm : 0 < mCoord i := Nat.cast_pos.mpr (modulus_pos (mem_sample_tuple (hs hi)))
    rw [location, div_lt_div_iff_of_pos_right hm, ← mul_div_assoc, div_le_div_iff_of_pos_right hm]
  have hsum : (∑ i ∈ s, X / mCoord i) = X * sampleMass s := by
    simp only [sampleMass, mul_sum, ← mul_div_assoc, mul_one]
  rw [he,hsum] at h
  rw [sampleCount, ← mul_div_cancel_left₀ (sampleMass s) hx0.ne',
    ← sub_div, abs_div, abs_of_pos hx0]
  apply (div_le_iff₀ hx0).mpr
  rw [mul_div_cancel_left₀ _ hx0.ne']
  rw [rpow_sub hx0, rpow_one] at h
  exact h.trans_eq (by ring)

/-- With the Erdős–Turán bound, the final log⁵ error has exponent 6δ
before any absorption into the main term. -/
theorem sharp_discrepancy {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hf : Lemma22 F d) :
    RectangleError F d := by
  obtain ⟨A,hA,hfour⟩ := hf
  obtain ⟨C,hC,hcard⟩ := box_card_estimate hd hdeg
  let D := etCoeff d A C
  have hD : 0 < D := etCoeff_pos d hA hC
  obtain ⟨_,_,hg⟩ := polynomial_growth F d hd hdeg
  refine ⟨25 + D, by positivity, ?_⟩
  filter_upwards [hfour,hg,eventually_modulus_gt hd 8, hcard,
    eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 3)]
    with X hFour hgr hm hc' hx hl
  have hx0 := zero_lt_one.trans hx
  have hl0 := log_pos hx
  have hne (n : ℕ) (hn : n ∈ window X) : 0 < value F n := by
    obtain ⟨h₁,h₂⟩ := (mem_window hx0.le n).mp hn
    exact (hgr n h₁ h₂).1
  have hm' (a) (ha : a ∈ tuples d X) : 2 * X < (modulus a : ℝ) := by
    linarith [hm a ha]
  let s := samples F d X
  let c := fun b => sampleCount (block s X b) X
  let w := fun b => sampleMass (block s X b)
  have hc : normalizedCount F d X = ∑ b ∈ boxes s X, c b := by
    rw [count_as_samples hd hx hne hm']
    exact (count_sum s X).symm
  have hw : localMass F d X = ∑ b ∈ boxes s X, w b := by
    rw [mass_as_samples hd hx (rho_mul F)]
    exact (mass_sum s X).symm
  rw [hc, hw]
  apply sum_rectangles _ c w (by positivity) hx
  · exact (boxes_card (F := F) hd hx hl).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  intro b hb
  have hu := base_large (F := F) hd hx hl hm hb
  have hbounds (i) (hi : i ∈ block s X b) :
      bucketBase X b ≤ mCoord i ∧ mCoord i ≤ binRatio X ^ 2 * bucketBase X b := by
    obtain ⟨h₁,h₂⟩ := block_size hd hx hl hi
    exact ⟨h₁,h₂.le⟩
  have h := sharp_block (F := F) hx hl hu (filter_subset _ _) hbounds
    (sharp_fixed hd hx hl hb hA hC (hc' b hb) (hFour b hb))
  refine h.trans (add_le_add ?_ ?_)
  · have hw0 : 0 ≤ w b := sum_nonneg fun i _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hw0) hl0.le
  · exact mul_le_mul_of_nonneg_right (show D ≤ 25 + D by linarith) (by positivity)

end PrimeFactors
