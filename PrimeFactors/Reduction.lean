import PrimeFactors.Absorb
import PrimeFactors.SmallMean

/-!
# Theorem 1.1 from the prime root mean and exponential sum bounds

The two hypotheses are spelled out as Lean propositions. In particular
neither the logarithmic mean for prime powers nor the interval discrepancy
estimate is assumed here.
-/

namespace PrimeFactors

theorem pairMean_of_fourier {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hroot : RootMean (rootWeight F))
    (hf : FourierInput F d) : PairMean F d :=
  pairMean_of_discrepancy hd hroot (rectangleError_of_fourier hd hdeg hroot hf)

/-- Single-polynomial statement, with the two remaining analytic inputs. -/
theorem main_of_fourier {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hroot : RootMean (rootWeight F)) (hf : FourierInput F d) :
    PositiveProportion F d :=
  main_of_means hd hdeg (pairMean_of_fourier hd hdeg hroot hf)
    (smallMean_of_rootMean hd hdeg hirr hroot)

/-- Conditional theorem. The required estimates are arguments, not axioms. -/
theorem reduction_to_two_estimates
    (roots : ∀ (d : ℕ) (F : Polynomial ℤ), 2 ≤ d → F.natDegree = d →
      Irreducible (F.map (Int.castRingHom ℚ)) → RootMean (rootWeight F))
    (fourier : ∀ (d : ℕ) (F : Polynomial ℤ), 2 ≤ d → F.natDegree = d →
      Irreducible (F.map (Int.castRingHom ℚ)) → FourierInput F d) :
    MainStatement := by
  intro d F hd hdeg hirr
  exact main_of_fourier hd hdeg hirr (roots d F hd hdeg hirr) (fourier d F hd hdeg hirr)

end PrimeFactors
