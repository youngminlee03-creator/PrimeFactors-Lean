import PrimeFactors.BWBase
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Initial coefficient and the prime-field character sum

A linear retraction of the algebraic closure onto the prime field extends
any given character. The fixed points of the first Frobenius iterate are
precisely the embedded prime-field elements.
-/
noncomputable section
namespace PrimeFactors
open Polynomial Finset
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

/-- The only monic polynomial of degree zero is 1, with empty root multiset. -/
theorem bw_initial (w : BWField p → ℂ) : bwCoeff p w 0 = 1 := by
  have he : bwMonics p 0 = {1} := by
    ext M
    rw [mem_bwMonics, mem_singleton]
    constructor
    · rintro ⟨hm, hd⟩
      exact (eq_C_of_natDegree_eq_zero hd).trans (by
        rw [← hd, coeff_natDegree, hm.leadingCoeff, map_one])
    · rintro rfl
      exact ⟨monic_one, natDegree_one⟩
  rw [bwCoeff, he, sum_singleton, bwWeight, aroots_one, Multiset.map_zero, Multiset.prod_zero]

/-- Extend the given character without imposing any invariance under Frobenius. -/
theorem bw_extend (ψ : ZMod p → ℂ) (hψ : PrimeCharacter ψ) :
    ∃ χ : BWField p → ℂ, PrimeCharacter χ ∧
      ∀ x : ZMod p, χ (algebraMap (ZMod p) (BWField p) x) = ψ x := by
  obtain ⟨f, _, hf⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule (ZMod p) (BWField p)) →ₗ[ZMod p] ZMod p)
    (by simp : (1 : BWField p) ∉ (⊥ : Submodule (ZMod p) (BWField p))) 1
  refine ⟨fun x => ψ (f x), ⟨fun x => hψ.norm _, ?_, ?_⟩, ?_⟩
  · intro x y
    rw [map_sub, hψ.sub]
  · rw [hf]
    exact hψ.nontrivial
  · intro x
    simp only [Algebra.algebraMap_eq_smul_one, f.map_smul, hf, smul_eq_mul, mul_one]

/-- At n = 1, the weighted sum is exactly the original complete sum, with
zero contributions at the poles. -/
theorem bw_sum_one (ψ : ZMod p → ℂ) (χ : BWField p → ℂ)
    (hχ : ∀ x : ZMod p, χ (algebraMap (ZMod p) (BWField p) x) = ψ x)
    (A B : Polynomial (ZMod p)) :
    bwSum p (bwRational p χ A B) 1 =
      ∑ x : ZMod p, if B.eval x = 0 then (0 : ℂ) else ψ (A.eval x / B.eval x) := by
  let j := algebraMap (ZMod p) (BWField p)
  symm
  rw [bwSum]
  refine sum_bij (fun x _ => j x) ?_ (fun _ _ _ _ h => j.injective h) ?_ ?_
  · intro x _
    rw [mem_bwFixed p Nat.one_pos, ← map_pow, ZMod.pow_card_pow]
  · intro y hy
    rw [mem_bwFixed p Nat.one_pos, pow_one] at hy
    obtain ⟨x, hx⟩ := primeInclusion_of_fixed hy
    exact ⟨x, mem_univ _, by rw [show j = primeInclusion (BWField p) p from
      Subsingleton.elim _ _]; exact hx⟩
  · intro x _
    have he (P : Polynomial (ZMod p)) : aeval (j x) P = j (P.eval x) :=
      eval₂_at_apply j x
    simp only [range_one, prod_singleton, pow_zero, pow_one, bwRational, he,
      map_eq_zero_iff j j.injective, ← map_div₀, j, hχ]

end PrimeFactors
