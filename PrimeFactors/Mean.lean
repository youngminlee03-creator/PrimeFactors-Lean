import PrimeFactors.Main
import PrimeFactors.PrimeMass
import PrimeFactors.Symmetric
import PrimeFactors.Rectangles

/-!
# Main term of Proposition 2.1

The prime root sum is assumed in qualitative form. The other input is
the discrepancy estimate after summing rectangles and expanding the
local factors multiplicatively in §4.
-/

noncomputable section
namespace PrimeFactors
open Filter Topology Real Finset

/-- Number of roots in the standard representatives modulo q. -/
def rho (F : Polynomial ℤ) (q : ℕ) : ℕ :=
  ((range q).filter fun r : ℕ => (q : ℤ) ∣ F.eval (r : ℤ)).card

def rootWeight (F : Polynomial ℤ) (p : ℕ) : ℝ := (rho F p : ℝ) / p

def normalizedCount (F : Polynomial ℤ) (d : ℕ) (X : ℝ) : ℝ :=
  (∑ n ∈ window X, ((pairs d X (value F n)).card : ℝ)) / X

/-- The two sums after expanding the local densities. The second sum is
over subsets of width d distinct primes, with each subset counted once. -/
def localMass (F : Polynomial ℤ) (d : ℕ) (X : ℝ) : ℝ :=
  (∑ p ∈ primeBand (2 * d * lowerExp d) (2 * d * upperExp d) X, rootWeight F p) *
  elementary (primeBand (lowerExp d) (upperExp d) X) (rootWeight F) (width d)

def RectangleError (F : Polynomial ℤ) (d : ℕ) : Prop :=
  Discrepancy (delta d) (normalizedCount F d) (localMass F d)

theorem localMass_limit {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d)
    (hroot : RootMean (rootWeight F)) :
    Tendsto (localMass F d) atTop (𝓝 (meanCoeff d)) := by
  have hs := scale_pos_cast d
  have hδ := delta_pos d
  have ha : 0 < lowerExp d := by unfold lowerExp; positivity
  have hab : lowerExp d < upperExp d :=
    div_lt_div_of_pos_right (by linarith) hs
  have hc : 0 < 2 * (d : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  have hp := band_limit hroot (mul_pos hc ha) (mul_lt_mul_of_pos_left hab hc)
  rw [mul_div_mul_left _ _ hc.ne'] at hp
  have hn (p : ℕ) : 0 ≤ rootWeight F p := by unfold rootWeight; positivity
  have hq := elementary_limit (primeBand (lowerExp d) (upperExp d)) (rootWeight F)
    hn _ (band_limit hroot ha hab) (band_small hroot ha) (width d)
  have h := hp.mul hq
  have hr : upperExp d / lowerExp d = (1 + 2 * delta d) / (1 + delta d) :=
    div_div_div_cancel_right₀ hs.ne' _ _
  rw [hr, ← mul_div_assoc, ← pow_succ'] at h
  exact h

/-- Conditional proof of the mean-value proposition. -/
theorem pairMean_of_discrepancy {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d)
    (hroot : RootMean (rootWeight F)) (hrect : RectangleError F d) : PairMean F d :=
  limit_of_discrepancy (delta_pos d) hrect (localMass_limit hd hroot)

/-- A second entry point using the prime root mean, the rectangle error and
the small-prime logarithmic mean. -/
theorem positiveProportion_of_estimates {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d)
    (hdeg : F.natDegree = d) (hroot : RootMean (rootWeight F))
    (hrect : RectangleError F d) (hsmall : SmallPrimeMean F) : PositiveProportion F d :=
  main_of_means hd hdeg (pairMean_of_discrepancy hd hroot hrect) hsmall

end PrimeFactors
