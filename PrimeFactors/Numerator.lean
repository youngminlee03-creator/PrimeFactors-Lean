import PrimeFactors.Poles
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# The numerator and denominator roots in Lemma 3.3

The identities g(u z) = D z distinguish the denominator roots −u z.
The numerator has smaller degree than their number and vanishes at
exactly the distinguished root among them.
-/

namespace PrimeFactors
open Polynomial

theorem lemma33_numerator {K : Type*} [Field K] [DecidableEq K]
    {R : Finset K} {z₀ D c : K} {g : Polynomial K} {u : K → K}
    (hz₀ : z₀ ∈ R) (hg : g.natDegree < R.card) (hD : D ≠ 0) (hc : c ≠ 0)
    (hu : ∀ z ∈ R, g.eval (u z) = D * z) :
    let E := R.image (fun z => -u z)
    let N := C c * (C (D * z₀) - g.comp (-X))
    E.card = R.card ∧ -u z₀ ∈ E ∧ N.natDegree < E.card ∧
      ∀ z ∈ E, N.eval z = 0 ↔ z = -u z₀ := by
  let E := R.image (fun z => -u z)
  have hinj : Set.InjOn (fun z => -u z) (↑R : Set K) := by
    intro z hz w hw he
    have he' : u z = u w := neg_injective he
    apply mul_left_cancel₀ hD
    rw [← hu z hz, ← hu w hw, he']
  have hcard : E.card = R.card := Finset.card_image_of_injOn hinj
  refine ⟨hcard, Finset.mem_image.mpr ⟨z₀, hz₀, rfl⟩, ?_, ?_⟩
  · rw [hcard, natDegree_C_mul hc]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
    rw [natDegree_C, natDegree_comp, natDegree_neg, natDegree_X, mul_one, Nat.zero_max]
    exact hg
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [eval_mul, eval_C, eval_sub, eval_C, eval_comp, eval_neg, eval_X, neg_neg, hu w hw,
      mul_eq_zero, or_iff_right hc, sub_eq_zero]
    exact ⟨fun h => congrArg (fun z => -u z) (mul_left_cancel₀ hD h).symm,
      fun h => congrArg (D * ·) (hinj hw hz₀ h).symm⟩

end PrimeFactors
