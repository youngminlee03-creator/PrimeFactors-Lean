import PrimeFactors.Intervals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Finite trigonometric smoothing for the discrepancy step. -/
noncomputable section
namespace PrimeFactors
open Filter Topology Finset Real

def phase (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
def grid (M j : ℕ) : ℝ := (j : ℝ) / M
def bump (k : ℕ) (x : ℝ) : ℝ := (Real.cos (Real.pi * x) ^ 2) ^ k
def gridMass (M k : ℕ) : ℝ := ∑ j ∈ range M, bump k (0 - grid M j)

/-- The paper needs only positive frequencies. -/
def FourierBound {ι : Type*} (s : Finset ι) (z : ι → ℝ) (k : ℕ) (E : ℝ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → h ≤ k → ‖∑ i ∈ s, phase (h * z i)‖ ≤ E

end PrimeFactors
