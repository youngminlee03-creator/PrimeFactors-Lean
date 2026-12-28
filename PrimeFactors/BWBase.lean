import PrimeFactors.ScalarOrthogonality
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Basic

noncomputable section
namespace PrimeFactors
open Polynomial Finset
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

abbrev BWField := AlgebraicClosure (ZMod p)

def bwMonics (n : ℕ) : Finset (Polynomial (ZMod p)) :=
  have hf : Finite {M : Polynomial (ZMod p) // M.Monic ∧ M.natDegree = n} :=
    Finite.of_equiv _ ((monicEquivDegreeLT (R := ZMod p) n).trans
      (degreeLTEquiv (ZMod p) n).toEquiv).symm
  ((Set.finite_coe_iff (s := {M : Polynomial (ZMod p) | M.Monic ∧ M.natDegree = n})).mp hf).toFinset

@[simp] theorem mem_bwMonics {n : ℕ} {M : Polynomial (ZMod p)} :
    M ∈ bwMonics p n ↔ M.Monic ∧ M.natDegree = n := by simp [bwMonics]

def bwFixed (n : ℕ) : Finset (BWField p) :=
  (X ^ (p^n) - X : Polynomial (BWField p)).roots.toFinset

def bwWeight (w : BWField p → ℂ) (M : Polynomial (ZMod p)) : ℂ :=
  ((M.aroots (BWField p)).map w).prod

def bwCoeff (w : BWField p → ℂ) (n : ℕ) : ℂ :=
  ∑ M ∈ bwMonics p n, bwWeight p w M

def bwSum (w : BWField p → ℂ) (n : ℕ) : ℂ :=
  ∑ x ∈ bwFixed p n, ∏ i ∈ range n, w (x ^ (p^i))

def bwRational (χ : BWField p → ℂ) (A B : Polynomial (ZMod p)) (x : BWField p) : ℂ :=
  if aeval x B = 0 then 0 else χ (aeval x A / aeval x B)


theorem mem_bwFixed (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) {x : BWField p} :
    x ∈ bwFixed p n ↔ x^(p^n) = x := by
  rw [bwFixed, Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero
    (BWField p) hn.ne' (Fact.out : p.Prime).one_lt), IsRoot.def, eval_sub,
    eval_pow, eval_X, sub_eq_zero]

end PrimeFactors
