import PrimeFactors.Weil
import Mathlib.Algebra.Field.ZMod

/-! The character hypotheses of Lemma 3.3 give a nontrivial additive
character in the sense of Mathlib. -/

namespace PrimeFactors

theorem exists_addChar {p : ℕ} [Fact p.Prime] {ψ : ZMod p → ℂ} (hψ : PrimeCharacter ψ) :
    ∃ χ : AddChar (ZMod p) ℂ, χ ≠ 1 ∧ ∀ x, χ x = ψ x := by
  have hzero : ψ 0 = 1 := by
    simpa only [sub_self, Complex.mul_conj', hψ.norm, Complex.ofReal_one, one_pow]
      using hψ.sub 0 0
  have hadd (x y : ZMod p) : ψ (x + y) = ψ x * ψ y := by
    rw [← sub_neg_eq_add, hψ.sub, ← zero_sub y, hψ.sub, hzero, one_mul, starRingEnd_self_apply]
  refine ⟨⟨ψ, hzero, hadd⟩, ?_, fun _ => rfl⟩
  intro he
  exact hψ.nontrivial (DFunLike.congr_fun he 1)

end PrimeFactors
