import PrimeFactors.Indexed
import PrimeFactors.Mertens

/-! The root-distribution hypothesis is eliminated by ideal counting. -/
noncomputable section
namespace PrimeFactors
open Filter Topology Real Finset

theorem localMass_irreducible {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    Tendsto (localMass F d) atTop (𝓝 (meanCoeff d)) := by
  have hs := scale_pos_cast d
  have hδ := delta_pos d
  have ha : 0 < lowerExp d := by unfold lowerExp; positivity
  have hab : lowerExp d < upperExp d :=
    div_lt_div_of_pos_right (by linarith) hs
  have hc : 0 < 2 * (d : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  have hp := prime_band_asymptotic hirr (mul_pos hc ha) (mul_lt_mul_of_pos_left hab hc)
  rw [mul_div_mul_left _ _ hc.ne'] at hp
  have hn (p : ℕ) : 0 ≤ rootWeight F p := by unfold rootWeight; positivity
  have hq := elementary_limit (primeBand (lowerExp d) (upperExp d)) (rootWeight F)
    hn _ (prime_band_asymptotic hirr ha hab) (prime_band_weight_small hirr ha) (width d)
  have h := hp.mul hq
  have hr : upperExp d / lowerExp d = (1 + 2 * delta d) / (1 + delta d) :=
    div_div_div_cancel_right₀ hs.ne' _ _
  rw [hr, ← mul_div_assoc, ← pow_succ'] at h
  exact h

theorem smallMean_irreducible {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) : SmallPrimeMean F :=
  smallMean_of_firstMoment hd hdeg hirr (root_firstMoment hirr)

theorem main_of_lemma22_only {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hf : Lemma22 F d) : PositiveProportion F d := by
  have hmass := localMass_irreducible hd hirr
  have hrect := rectangleError_of_mass hd hdeg hmass (fourier_of_lemma22 hd hf)
  exact main_of_means hd hdeg (limit_of_discrepancy (delta_pos d) hrect hmass)
    (smallMean_irreducible hd hdeg hirr)

theorem main_of_index_and_weil {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hi : IndexInput F d) (bw : SimplePoleWeil) : PositiveProportion F d :=
  main_of_lemma22_only hd hdeg hirr
    (lemma22_of_separation hd (separation_of_rational bw hd (separation_of_index hd hdeg hi)))

theorem main_of_exponential_estimate
    (h : ∀ (d : ℕ) (F : Polynomial ℤ), 2 ≤ d → F.natDegree = d →
      Irreducible (F.map (Int.castRingHom ℚ)) → Lemma22 F d) : MainStatement :=
  fun d F hd hdeg hirr => main_of_lemma22_only hd hdeg hirr (h d F hd hdeg hirr)

end PrimeFactors
