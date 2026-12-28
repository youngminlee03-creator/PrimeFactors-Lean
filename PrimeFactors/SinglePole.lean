import PrimeFactors.Weil
import Mathlib.FieldTheory.Finite.Basic

/-!
# A single pole in the complete character sum of Lemma 3.3

Both the pole and its nonzero residue descend to the prime field. After a
translation, inversion and scaling permute this field. Removing the term
at the pole leaves a sum of norm exactly one.
-/

noncomputable section
namespace PrimeFactors
open Finset
open scoped ComplexConjugate

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]

/-- The canonical copy of the prime field inside the splitting field. -/
def primeInclusion (K : Type*) [Field K] (p : ℕ) [CharP K p] : ZMod p →+* K :=
  ZMod.castHom (m := p) dvd_rfl K

theorem primeInclusion_of_fixed [CharP K p] {x : K} (hx : x ^ p = x) :
    ∃ a : ZMod p, primeInclusion K p a = x := by
  obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p K).mp ((Subfield.mem_bot_iff_pow_eq_self K p).mpr hx)
  exact ⟨(n : ZMod p), (map_intCast (primeInclusion K p) n).trans hn⟩

theorem PrimeCharacter.restrict [CharP K p] {χ : K → ℂ} (hχ : PrimeCharacter χ) :
    PrimeCharacter (fun x : ZMod p => χ (primeInclusion K p x)) where
  norm _ := hχ.norm _
  sub x y := by rw [map_sub, hχ.sub]
  nontrivial := by rw [map_one]; exact hχ.nontrivial

theorem sum_range_primeField (g : ZMod p → ℂ) :
    (∑ i ∈ range p, g (i : ZMod p)) = ∑ x : ZMod p, g x := by
  exact sum_nbij' (fun i : ℕ => (i : ZMod p)) ZMod.val
    (fun _ _ => mem_univ _) (fun x _ => mem_range.mpr x.val_lt)
    (fun _ h => ZMod.val_natCast_of_lt (mem_range.mp h))
    (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)

/-- Translation by one annihilates the complete sum of a nontrivial character. -/
theorem PrimeCharacter.sum_zero [Fintype K] {χ : K → ℂ} (hχ : PrimeCharacter χ) :
    ∑ x : K, χ x = 0 := by
  have h := (Equiv.subRight (1 : K)).sum_comp χ
  simp only [Equiv.subRight_apply, hχ.sub, ← sum_mul] at h
  by_contra hne
  have he : conj (χ 1) = 1 := (mul_eq_left₀ hne).mp h
  exact hχ.nontrivial (by simpa using congrArg (fun z : ℂ => conj z) he)

theorem PrimeCharacter.single_fraction [Fintype K] [DecidableEq K]
    {χ : K → ℂ} (hχ : PrimeCharacter χ) {a : K} (ha : a ≠ 0) (u : K) :
    ‖∑ x : K, if x = u then (0 : ℂ) else χ (a / (x-u))‖ = 1 := by
  let e : K ≃ K :=
    { toFun := fun x => a / (x-u)
      invFun := fun y => a / y + u
      left_inv := fun _ => by simp only [div_div_cancel₀ ha, sub_add_cancel]
      right_inv := fun _ => by simp only [add_sub_cancel_right, div_div_cancel₀ ha] }
  have hall : ∑ x : K, χ (a / (x-u)) = 0 := (e.sum_comp χ).trans hχ.sum_zero
  have hterm (x : K) : (if x = u then (0 : ℂ) else χ (a / (x-u))) =
      χ (a / (x-u)) - if x = u then χ 0 else 0 := by
    by_cases hx : x = u <;> simp [hx]
  simp_rw [hterm, sum_sub_distrib, hall]
  simp [hχ.norm]

/-- Unconditional one-pole case of SimplePoleWeil, including the exact norm. -/
theorem single_pole_norm [CharP K p] [DecidableEq K] {χ : K → ℂ} (hχ : PrimeCharacter χ)
    {s : Finset K} {f : K → K} (hf : IsPoleSupport f s) (hs : s.card = 1)
    (hF : ∀ x, f (x ^ p) = f x ^ p) :
    ‖∑ i ∈ range p, localWave χ s f (i : ℤ)‖ = 1 := by
  obtain ⟨u, rfl⟩ := card_eq_one.mp hs
  have hnon : f u ≠ 0 := (hf u).mp (mem_singleton_self _)
  have hu : u ^ p = u := mem_singleton.mp ((hf (u ^ p)).mpr (by
    rw [hF]; exact pow_ne_zero p hnon))
  have hfu : f u ^ p = f u := by rw [← hF, hu]
  obtain ⟨v, hv⟩ := primeInclusion_of_fixed hu
  obtain ⟨a, ha⟩ := primeInclusion_of_fixed hfu
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hnon (ha.symm.trans (map_zero _))
  let g (x : ZMod p) := if x = v then (0 : ℂ) else χ (primeInclusion K p (a / (x-v)))
  have hg (i : ℕ) : localWave χ {u} f (i : ℤ) = g (i : ZMod p) := by
    have hi : (i : ZMod p) = v ↔ (i : K) = u := by
      rw [← (primeInclusion K p).injective.eq_iff, map_natCast, hv]
    simp only [localWave, Int.cast_natCast, mem_singleton, poleSum, sum_singleton,
      g, hi, map_div₀, map_sub, map_natCast, ha, hv]
  simp_rw [hg]
  rw [sum_range_primeField]
  exact (hχ.restrict (p := p)).single_fraction ha0 v

end PrimeFactors
end
