import PrimeFactors.WeilReduction
import PrimeFactors.ArtinSchreier
import PrimeFactors.Additive
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect

/-!
# The cited complete-sum estimate

The proposition below records the proper-fraction case of the cited lemma
as a hypothesis. We check the character, the Artin–Schreier obstruction
over the algebraic closure and the exact number of distinct denominator roots.
-/

noncomputable section
namespace PrimeFactors
open Finset Polynomial
open scoped Classical

def EichenauerNiederreiterLemma1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (χ : AddChar (ZMod p) ℂ), χ ≠ 1 →
    ∀ A B : Polynomial (ZMod p), B ≠ 0 → A.natDegree < B.natDegree →
      (∀ T : RatFunc (AlgebraicClosure (ZMod p)),
        let K := AlgebraicClosure (ZMod p)
        let j := algebraMap (ZMod p) K
        let ι := algebraMap (Polynomial K) (RatFunc K)
        ι (A.map j) / ι (B.map j) ≠ T ^ p - T) →
      ‖∑ x : ZMod p with B.eval x ≠ 0, χ (A.eval x / B.eval x)‖ ≤
        ((B.natDegree : ℝ) + ((B.aroots (AlgebraicClosure (ZMod p))).toFinset.card : ℝ) - 2)
          * Real.sqrt p + 1

theorem fraction_of_cited_bound (h : EichenauerNiederreiterLemma1) : PolynomialFractionWeil := by
  intro p hp ψ hψ A B hb hsq hcop hlt hdeg hsmall
  obtain ⟨χ,hχ,heq⟩ := exists_addChar hψ
  let K := AlgebraicClosure (ZMod p)
  let j := algebraMap (ZMod p) K
  have has : ∀ T : RatFunc K,
      algebraMap (Polynomial K) (RatFunc K) (A.map j) /
        algebraMap (Polynomial K) (RatFunc K) (B.map j) ≠ T ^ p - T := by
    intro T
    exact fraction_not_artin_schreier hp.out.two_le (hb.map j)
      ((Polynomial.isCoprime_map j).mpr hcop)
      (by rw [natDegree_map]; exact hdeg) (by rw [natDegree_map]; exact hsmall) T
  have hsep : B.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have hcard : (B.aroots K).toFinset.card = B.natDegree := by
    rw [aroots_def, Multiset.toFinset_card_of_nodup (nodup_roots hsep.map)]
    exact (natDegree_eq_card_roots (IsAlgClosed.splits_codomain B)).symm
  have hc := h p χ hχ A B hb.ne_zero hlt has
  rw [hcard, ← two_mul, sum_filter] at hc
  simpa only [heq, ne_eq, ite_not] using hc

end PrimeFactors
