import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import PrimeFactors.Sparse

/-! Finite norm cutoffs and residue degree one primes. -/
noncomputable section
open NumberField Ideal Real Finset
open scoped Classical
namespace PrimeFactors
variable (K : Type) [Field K] [NumberField K]

abbrev overPrime (p : ℕ) := primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)

def degreeOne (p : ℕ) : ℕ :=
  ((overPrime K p).filter (fun P => (Ideal.span {(p : ℤ)}).inertiaDeg P = 1)).card

def idealBox (X : ℝ) : Finset (Ideal (𝓞 K)) :=
  (Ideal.finite_setOf_absNorm_le (S := 𝓞 K) ⌊X⌋₊).toFinset.filter fun I => I ≠ ⊥

def idealA (X : ℝ) : ℝ := (idealBox K X).card

variable {K}
theorem mem_idealBox {X : ℝ} {I : Ideal (𝓞 K)} :
    I ∈ idealBox K X ↔ I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ X := by
  simp only [idealBox, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq, and_comm]
  refine and_congr_right fun h => ?_
  have hI : Ideal.absNorm I ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h
  exact Nat.le_floor_iff' hI

end PrimeFactors
