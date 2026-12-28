import PrimeFactors.ModWave
import PrimeFactors.SinglePole
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Extension of the standard additive character

A linear functional on the splitting field, normalized at 1, retracts
onto the prime field. Its values on integers give the prescribed phases,
regardless of the extension degree.
-/

noncomputable section
namespace PrimeFactors
open scoped ComplexConjugate

private lemma phase_sub_conj (x y : ℝ) :
    phase (x - y) = phase x * conj (phase y) := by
  rw [phase, phase, phase, ← Complex.exp_conj, ← Complex.exp_add]
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

private lemma phase_one_div_ne_one {q : ℕ} (hq : q.Prime) :
    phase (1 / (q : ℝ)) ≠ 1 := by
  intro he
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
  have hr : 1 / (q : ℝ) = n := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ (show 2 * (Real.pi : ℂ) * Complex.I ≠ 0 from
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
    push_cast at hn ⊢
    rw [← hn]
    ring
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hmul : (1 : ℤ) = (q : ℤ) * n := by
    exact_mod_cast (div_eq_iff hq').mp hr |>.trans (mul_comm _ _)
  exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp ⟨n,by simpa using hmul⟩)

theorem exists_primeCharacter (L : Type*) [Field L] (q : ℕ) [Fact q.Prime] [CharP L q] :
    ∃ χ : L → ℂ, PrimeCharacter χ ∧ ∀ n : ℤ, χ (n : L) = phase ((n : ℝ) / q) := by
  letI : Algebra (ZMod q) L := (primeInclusion L q).toAlgebra
  have hp : q.Prime := Fact.out
  obtain ⟨f, _, hf⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule (ZMod q) L) →ₗ[ZMod q] ZMod q)
    (by simp : (1 : L) ∉ (⊥ : Submodule (ZMod q) L)) 1
  let χ : L → ℂ := fun x => modWave q 1 ((f x).val : ℤ)
  have val (x : L) : (((f x).val : ℤ) : ZMod q) = f x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hχ (x : L) (n : ℤ) (hn : (n : ZMod q) = f x) : χ x = phase ((n : ℝ) / q) := by
    apply modWave_eq hp.pos isCoprime_one_left
    rw [mul_one, ← ZMod.intCast_eq_intCast_iff]
    exact hn.trans (val x).symm
  refine ⟨χ,⟨?_,?_,?_⟩,?_⟩
  · intro x
    rw [hχ x _ (val x)]
    exact Complex.norm_exp_ofReal_mul_I _
  · intro x y
    have hxy : ((((f x).val : ℤ) - (f y).val : ℤ) : ZMod q) = f (x-y) := by
      rw [Int.cast_sub, val, val, map_sub]
    rw [hχ (x-y) _ hxy, hχ x _ (val x), hχ y _ (val y), Int.cast_sub, sub_div, phase_sub_conj]
  · rw [hχ 1 1 (by rw [hf, Int.cast_one]), Int.cast_one]
    exact phase_one_div_ne_one hp
  · intro n
    apply hχ
    simpa only [zsmul_eq_mul, hf, mul_one] using (map_zsmul f n (1 : L)).symm

variable {L : Type*} [Field L] {q : ℕ} [Fact q.Prime] [CharP L q]

theorem modWave_eq_character [DecidableEq L] {χ : L → ℂ}
    (hχ : ∀ n : ℤ, χ (n : L) = phase ((n : ℝ) / q)) (a n : ℤ) :
    modWave q a n = if (a : L) = 0 then 0 else χ ((n : L) / a) := by
  have hp : q.Prime := Fact.out
  have hc : IsCoprime a (q : ℤ) ↔ (a : L) ≠ 0 := by
    rw [isCoprime_comm, (Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd,
      ne_eq, CharP.intCast_eq_zero_iff L q]
  split
  · next ha => exact modWave_zero (mt hc.mp (not_not.mpr ha)) _
  · next ha =>
    obtain ⟨v,hv⟩ := modWave_solution (hc.mpr ha) n
    have he : (v : L) = (n : L) / a := by
      rw [eq_div_iff ha, ← Int.cast_mul]
      exact (CharP.intCast_eq_intCast L q).mpr hv
    rw [modWave_eq hp.pos (hc.mpr ha) hv, ← hχ, he]

end PrimeFactors
