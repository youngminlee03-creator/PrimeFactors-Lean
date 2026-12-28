import PrimeFactors.Boxes
import PrimeFactors.Trig
import PrimeFactors.Smoothing
import PrimeFactors.GridSets

/-!
Instead of invoking the full Erdős–Turán theorem, use a finite grid with
a cosine kernel. The resulting power saving is smaller but is sufficient
for the limit in Proposition 2.1, with the same main term.
-/

noncomputable section
namespace PrimeFactors
open Finset Real Filter Topology

/-- A finite discrepancy estimate using positive Fourier frequencies only. -/
theorem fixed_of_fourier {ι : Type*} {s : Finset ι} {z : ι → ℝ} {t E : ℝ}
    (ht : 2 ≤ t) (htail : t^16 * exp (-t) ≤ 1/2) (he : 0 ≤ E)
    (hz : ∀ i ∈ s, 0 ≤ z i ∧ z i < 1) (hf : FourierBound s z (freq t) E) :
    FixedIntervals s z ((s.card : ℝ) * (9/t^5) + 2*t^11*E) := by
  have hk := Nat.lt_succ_self (freq t)
  have hm := Nat.succ_pos (freq t)
  have ht0 : 0 < t := by linarith
  have hη : 0 < 1 / t^5 := by positivity
  have hη' : 1 / t^5 ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (ht.trans
      (le_self_pow₀ (by linarith) (by decide)))
  have h := smoothing_bound hm he hη (exp_pos (-t)).le hz
    (grid_mass_eq hk) (grid_fourier hk he hf) (freq_tail ht)
    (fun _ _ ha hab hb => grid_sets hm ha hab hb hη hη')
  intro a b ha hab hb
  exact (h a b ha hab hb).trans (add_le_add
    (mul_le_mul_of_nonneg_left (freq_coeff ht htail) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (freq_bounds ht).2.2.2 he))

/-- Every modulus in this sample is at most X*t^4. This converts the
error proportional to the number of samples into a relative error. -/
theorem card_vs_mass {d : ℕ} {X : ℝ} {F : Polynomial ℤ} {s : Finset Sample}
    (hd : 2 ≤ d) (hx : 1 < X) (hs : s ⊆ samples F d X) :
    (s.card : ℝ) ≤ X * (X ^ (delta d / 2)) ^ 4 * sampleMass s := by
  have hx0 := zero_lt_one.trans hx
  rw [sampleMass, mul_sum, ← mul_one (s.card : ℝ), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  have h := mem_sample_tuple (hs hi)
  have hm : 0 < mCoord i := Nat.cast_pos.mpr (modulus_pos h)
  rw [← mul_div_assoc, mul_one, one_le_div hm, ← rpow_mul_natCast hx0.le]
  have he : X * X ^ (delta d / 2 * ((4 : ℕ) : ℝ)) = X ^ (1 + 2 * delta d) := by
    rw [rpow_add hx0, rpow_one]
    congr 2
    push_cast
    ring
  rw [he]
  exact (modulus_size hd hx h).2.le

/-- Apply the grid estimate inside one occupied rectangle. -/
theorem block_error {d : ℕ} {X A U : ℝ} {F : Polynomial ℤ} {s : Finset Sample}
    (hd : 2 ≤ d) (hx : 1 < X) (hl : 3 ≤ log X) (ha : 0 < A)
    (hu : 2*X < U) (hs : s ⊆ samples F d X)
    (hb : ∀ i ∈ s, U ≤ mCoord i ∧ mCoord i ≤ binRatio X ^ 2 * U)
    (ht : 2 ≤ X ^ (delta d / 2)) (hlog : log X ≤ X ^ (delta d / 2))
    (htail : (X ^ (delta d / 2))^16 * exp (-(X ^ (delta d / 2))) ≤ 1/2)
    (hf : FourierBound s location (freq (X ^ (delta d / 2)))
      (A * X / (X ^ (delta d / 2))^12)) :
    |sampleCount s X - sampleMass s| ≤
      15 * sampleMass s / log X + 2 * A / X ^ (delta d / 2) := by
  let t := X ^ (delta d / 2)
  have hx0 := zero_lt_one.trans hx
  have hl0 := log_pos hx
  have ht0 : 0 < t := rpow_pos_of_pos hx0 _
  have hw : 0 ≤ sampleMass s := sum_nonneg fun i _ =>
    div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hfix := fixed_of_fourier ht htail (by positivity :
      0 ≤ A * X / (X ^ (delta d / 2))^12) (fun i hi => location_bounds (hs hi)) hf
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
  have hcard : (s.card : ℝ) * (9/t^5) ≤ 9*X*sampleMass s / log X := by
    calc
      _ ≤ X * t^4 * sampleMass s * (9/t^5) :=
        mul_le_mul_of_nonneg_right (card_vs_mass hd hx hs) (by positivity)
      _ = 9*X*sampleMass s / t := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hl0 hlog
  have hfreq : 2*t^11*(A*X/t^12) = 2*A*X/t := by field_simp
  rw [sampleCount, ← mul_div_cancel_left₀ (sampleMass s) hx0.ne',
    ← sub_div, abs_div, abs_of_pos hx0]
  apply (div_le_iff₀ hx0).mpr
  rw [mul_div_cancel_left₀ _ hx0.ne']
  dsimp only [t] at hcard hfreq
  simp only [div_eq_mul_inv] at h hcard hfreq ⊢
  linarith only [h, hcard, hfreq]

/-- A consequence needed from the exponential sum estimate in Lemma 2.2,
expressed in X on the common geometric grid. Every sum is over the
actual roots indexed by (p, set of primes in Q, residue). -/
def FourierInput (F : Polynomial ℤ) (d : ℕ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop, ∀ b ∈ boxes (samples F d X) X,
    ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ X ^ (8 * delta d) →
      ‖∑ i ∈ block (samples F d X) X b, phase (h * location i)‖ ≤
        A * X ^ (1 - 6 * delta d)

theorem grid_frequencies {d : ℕ} {X A : ℝ} {s : Finset Sample}
    (hx : 1 < X) (ht : 2 ≤ X ^ (delta d / 2))
    (h : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ X ^ (8 * delta d) →
      ‖∑ i ∈ s, phase (h * location i)‖ ≤ A * X ^ (1 - 6 * delta d)) :
    FourierBound s location (freq (X ^ (delta d / 2)))
      (A * X / (X ^ (delta d / 2))^12) := by
  have hx0 := zero_lt_one.trans hx
  intro j hj hj'
  have hbound : (j : ℝ) ≤ X ^ (8 * delta d) := by
    refine (Nat.cast_le.mpr hj').trans ((freq_bounds ht).2.1.trans ?_)
    rw [← rpow_mul_natCast hx0.le]
    apply rpow_le_rpow_of_exponent_le hx.le
    push_cast
    linarith [delta_pos d]
  have hh := h j hj hbound
  rw [rpow_sub hx0, rpow_one, ← mul_div_assoc] at hh
  rw [← rpow_mul_natCast hx0.le, show delta d / 2 * ((12 : ℕ) : ℝ) = 6 * delta d by
    push_cast; ring]
  exact hh

/-- Summing the moving-interval errors over the actual boxes gives an
error with power saving δ/2 after normalization by X. -/
theorem discrepancy_of_fourier {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hf : FourierInput F d) :
    Discrepancy (delta d / 12) (normalizedCount F d) (localMass F d) := by
  obtain ⟨A,hA,hfour⟩ := hf
  obtain ⟨_,_,hg⟩ := polynomial_growth F d hd hdeg
  refine ⟨25 + 2*A, by positivity, ?_⟩
  filter_upwards [hfour,hg,eventually_modulus_gt hd 8, eventual_grid_parameters d,
    eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 3)]
    with X hFour hgr hm hparam hx hl
  obtain ⟨ht, hlog, htail⟩ := hparam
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
  have h := block_error (F := F) hd hx hl hA hu (filter_subset _ _) hbounds ht hlog htail
    (grid_frequencies hx ht (hFour b hb))
  refine h.trans (add_le_add ?_ ?_)
  · have hw0 : 0 ≤ w b := sum_nonneg fun i _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hw0) hl0.le
  · rw [show 6 * (delta d / 12) = delta d / 2 by ring, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (show 2*A ≤ 25 + 2*A by linarith).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))

end PrimeFactors
