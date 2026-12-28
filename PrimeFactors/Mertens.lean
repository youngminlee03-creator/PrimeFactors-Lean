import PrimeFactors.IdealError
import PrimeFactors.KummerRoots
import PrimeFactors.MomentBands
import PrimeFactors.RootCounts

/-! The first prime moment for any polynomial irreducible over ℚ.
No analytic estimate on polynomial roots is assumed. -/

noncomputable section
namespace PrimeFactors
open Filter Topology Real Finset

/-- Changes at finitely many primes do not affect the first moment. -/
theorem firstMoment_congr {w v : ℕ → ℝ} (hv : FirstMoment v)
    (he : ∀ᶠ p : ℕ in atTop, p.Prime → w p = v p) : FirstMoment w := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  let g := fun p : ℕ => w p * log p - v p * log p
  let C := ∑ p ∈ primeThrough N, g p
  unfold FirstMoment at hv ⊢
  have h := hv.add ((tendsto_const_nhds (x := C)).div_atTop tendsto_log_atTop)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (N : ℝ)] with X hx
  have hx0 := (Nat.cast_nonneg N).trans hx
  have hsub : primeThrough N ⊆ primeThrough X := fun p hp => by
    obtain ⟨hpr,hp'⟩ := (mem_primeThrough (Nat.cast_nonneg N)).mp hp
    exact (mem_primeThrough hx0).mpr ⟨hpr,hp'.trans hx⟩
  have heq : C = ∑ p ∈ primeThrough X, g p := by
    apply sum_subset hsub
    intro p hp hn
    have hpr := ((mem_primeThrough hx0).mp hp).1
    have hnp : N ≤ p := le_of_not_gt fun hlt => hn ((mem_primeThrough
      (Nat.cast_nonneg N)).mpr ⟨hpr, Nat.cast_le.mpr hlt.le⟩)
    simp [g,hN _ hnp hpr]
  rw [← add_div, heq]
  simp only [g, sum_sub_distrib, add_sub_cancel]

theorem root_firstMoment {F : Polynomial ℤ} (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    FirstMoment (rootWeight F) := by
  obtain ⟨K,_,_,hK⟩ := exists_degreeOne hirr
  apply firstMoment_congr (v := fun p => (degreeOne K p : ℝ) / p) (degreeOne_moment K)
  filter_upwards [hK] with p hp
  intro hpr
  rw [rootWeight,hp hpr]

theorem prime_band_asymptotic {F : Polynomial ℤ} (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun X : ℝ => ∑ p ∈ primeBand a b X, rootWeight F p) atTop (𝓝 (log (b / a))) :=
  band_limit_of_moment (root_firstMoment hirr) (fun p => by unfold rootWeight; positivity) ha hab

theorem prime_band_weight_small {F : Polynomial ℤ} (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    {a b : ℝ} (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ p ∈ primeBand a b X, rootWeight F p ≤ ε := by
  obtain ⟨C,_,hC⟩ := rho_prime_power_bounded F hirr
  filter_upwards [(tendsto_rpow_atTop ha).eventually (eventually_ge_atTop (C / ε))] with X hX
  intro p hp
  obtain ⟨hpr,hlo,_⟩ := mem_primeBand.mp hp
  have hr := hC p hpr 1 le_rfl
  rw [pow_one] at hr
  exact (div_le_iff₀ (Nat.cast_pos.mpr hpr.pos)).mpr
    (hr.trans (by rw [mul_comm]; exact (div_le_iff₀ hε).mp (hX.trans hlo)))

end PrimeFactors
