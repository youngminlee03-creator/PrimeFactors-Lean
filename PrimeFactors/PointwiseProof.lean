import PrimeFactors.ETRectangles
import PrimeFactors.IndicatorSharp
import PrimeFactors.MertensSharp
import PrimeFactors.Duplicates

/-! The pointwise argument of §3 and §4, using a proved Mertens estimate
for the two prime ranges. The quantitative bound cited in §4 suffices too. -/
noncomputable section
namespace PrimeFactors
open Filter Real Finset Topology

variable {F : Polynomial ℤ} {d : ℕ}

theorem proposition21_from_roots (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) (hr : PrimeRootEstimate F) :
    PairMean F d := by
  obtain ⟨_,hc⟩ := hr
  have hm := localMass_limit_from_duplicates hd hdeg
    (band_limit (rootMean_of_closed (w := rootWeight F) hc))
  exact limit_of_discrepancy (delta_pos d)
    (sharp_discrepancy hd hdeg (lemma22_pointwise hd hdeg hirr)) hm

theorem proposition21_pointwise (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) : PairMean F d :=
  proposition21_from_roots hd hdeg hirr (root_estimate_of_weighted (weighted_prime_roots hirr))

theorem small_prime_asymptotic (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) (C : ℝ) (hC : 1 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop,
      |(∑ n ∈ window X, small (value F n) (C*X)) - X * log X| ≤ A * X :=
  small_sharp hd hdeg hirr (weighted_prime_roots hirr) C hC

theorem indicator_error (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop,
      ((pairSet F d X).card : ℝ) - tau d * X - D * X / log X ≤
        ((goodSet F d X).card : ℝ) :=
  indicator_sharp hd hdeg hirr (weighted_prime_roots hirr)

theorem seven_lower_of_means (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hp : PairMean F d)
    (herror : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop,
      ((pairSet F d X).card : ℝ) - tau d * X - D * X / log X ≤
        ((goodSet F d X).card : ℝ)) :
    ∃ u : ℝ → ℝ, Tendsto u atTop (𝓝 (7 * tau d)) ∧
      ∀ᶠ X : ℝ in atTop, u X ≤ ((goodSet F d X).card : ℝ) / X := by
  obtain ⟨D,_,hD⟩ := herror
  obtain ⟨_,_,hc⟩ := indicator_count hd hdeg
  have ht : Tendsto (fun X : ℝ => D / log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have ha := ((weight_limit hd hp).sub_const (tau d)).sub ht
  rw [show 8 * tau d - tau d - 0 = 7 * tau d by ring] at ha
  refine ⟨_,ha,?_⟩
  filter_upwards [hc,hD,eventually_gt_atTop (1 : ℝ)] with X hs he hx
  have hx0 := zero_lt_one.trans hx
  change (∑ n ∈ window X, weight d X (value F n)) / X - tau d - D / log X ≤ _
  rw [le_div_iff₀ hx0, sub_mul, sub_mul, div_mul_cancel₀ _ hx0.ne', div_mul_eq_mul_div]
  exact (sub_le_sub (sub_le_sub hs.1 le_rfl) le_rfl).trans he

end PrimeFactors
