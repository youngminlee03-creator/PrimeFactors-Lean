import PrimeFactors.Mean
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Localization.Integral

/-!
# Uniform upper bound for lifting roots to prime powers

For an irreducible polynomial over ℚ we clear denominators in a Bézout
identity for the polynomial and its derivative. If the resulting nonzero
integer is D and e is the exponent of p in D, two roots modulo p^k which
agree modulo p^(e+1) already agree modulo p^(k-e). This yields at most
p^(2e) lifts of each root modulo p, including at the exceptional primes.
-/

noncomputable section
namespace PrimeFactors
open Polynomial Finset IsLocalization

/-- Clear the denominators on the two sides of the rational Bézout identity. -/
theorem integral_bezout (F : Polynomial ℤ)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    ∃ D : ℤ, D ≠ 0 ∧ ∃ A B : Polynomial ℤ, A * F + B * F.derivative = C D := by
  obtain ⟨a, b, hab⟩ := hirr.separable
  rw [derivative_map] at hab
  obtain ⟨m, ha⟩ := integerNormalization_map_to_map (nonZeroDivisors ℤ) a
  obtain ⟨n, hb⟩ := integerNormalization_map_to_map (nonZeroDivisors ℤ) b
  refine ⟨(m : ℤ) * (n : ℤ), mul_ne_zero (nonZeroDivisors.coe_ne_zero m)
    (nonZeroDivisors.coe_ne_zero n), C (n : ℤ) * integerNormalization (nonZeroDivisors ℤ) a,
    C (m : ℤ) * integerNormalization (nonZeroDivisors ℤ) b, ?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb, zsmul_eq_mul]
  simp only [algebraMap_int_eq, Int.coe_castRingHom, C_eq_intCast, Int.cast_mul, C_mul]
  convert congrArg (fun z : Polynomial ℚ => ((m : ℤ) : Polynomial ℚ) *
    ((n : ℤ) : Polynomial ℚ) * z) hab using 1 <;> ring

/-- Cancelling all but at most e powers of a prime in a product. -/
private lemma cancel_prime_power {p x y : ℤ} {k e : ℕ} (hp : Prime p)
    (hn : ¬ p ^ (e + 1) ∣ y) (h : p ^ k ∣ x * y) : p ^ (k - e) ∣ x := by
  induction e generalizing k y with
  | zero =>
    rw [pow_one] at hn
    exact hp.pow_dvd_of_dvd_mul_right k hn h
  | succ e ih =>
    by_cases hpy : p ∣ y
    · obtain ⟨z, rfl⟩ := hpy
      cases k with
      | zero => simp
      | succ k =>
        rw [pow_succ' p (e + 1), mul_dvd_mul_iff_left hp.ne_zero] at hn
        rw [pow_succ', mul_left_comm x p z, mul_dvd_mul_iff_left hp.ne_zero] at h
        rw [Nat.succ_sub_succ_eq_sub]
        exact ih hn h
    · exact (pow_dvd_pow p (Nat.sub_le _ _)).trans (hp.pow_dvd_of_dvd_mul_right k hpy h)

/-- Two roots in a common small residue class are close at the finer scale.
We use the quotient by X−y as the divided difference of F. -/
theorem close_roots {F A B : Polynomial ℤ} {D : ℤ}
    (hbez : A * F + B * F.derivative = C D) {p k e : ℕ} (hp : p.Prime)
    (hn : ¬ (p : ℤ) ^ (e + 1) ∣ D) {x y : ℤ}
    (hx : (p : ℤ) ^ k ∣ F.eval x) (hy : (p : ℤ) ^ k ∣ F.eval y)
    (hxy : (p : ℤ) ^ (e + 1) ∣ x - y) : (p : ℤ) ^ (k - e) ∣ x - y := by
  by_cases he : e + 1 ≤ k
  · have hsub := congrArg (fun P : Polynomial ℤ => P.eval x)
      (X_sub_C_mul_divByMonic_eq_sub_modByMonic F y)
    simp only [modByMonic_X_sub_C_eq_C_eval, eval_mul, eval_sub, eval_X, eval_C] at hsub
    have hd := congrArg (fun P : Polynomial ℤ => P.eval x)
      (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative F y)
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C] at hd
    apply cancel_prime_power (y := (F /ₘ (X - C y)).eval x) (Nat.prime_iff_prime_int.mp hp)
    · intro hq
      have hder : (p : ℤ) ^ (e + 1) ∣ F.derivative.eval x := by
        rw [← hd]
        exact dvd_add hq (dvd_mul_of_dvd_left hxy _)
      apply hn
      have h := congrArg (fun P : Polynomial ℤ => P.eval x) hbez
      simp only [eval_add, eval_mul, eval_C] at h
      rw [← h]
      exact dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow _ he).trans hx) _)
        (dvd_mul_of_dvd_right hder _)
    · rw [hsub]
      exact dvd_sub hx hy
  · rw [Nat.sub_eq_zero_of_le (by omega : k ≤ e), pow_zero]
    exact one_dvd _

/-- Reduce a root modulo any divisor of the original modulus. -/
theorem root_reduce_mod {F : Polynomial ℤ} {q m x : ℕ}
    (hd : q ∣ m) (hx : (m : ℤ) ∣ F.eval (x : ℤ)) :
    (q : ℤ) ∣ F.eval ((x % q : ℕ) : ℤ) := by
  have hqx : (q : ℤ) ∣ F.eval (x : ℤ) := (Int.natCast_dvd_natCast.mpr hd).trans hx
  apply (dvd_sub_right hqx).mp
  exact (Nat.modEq_iff_dvd.mp (Nat.mod_modEq x q)).trans (sub_dvd_eval_sub _ _ F)

private lemma eq_of_digits {x y q : ℕ} (hm : x % q = y % q) (hd : x / q = y / q) :
    x = y := by
  have h := Nat.mod_add_div x q
  rw [hm, hd, Nat.mod_add_div] at h
  exact h.symm

/-- Retain the residue modulo p, the next e base-p digits and the top e
digits. The two blocks may overlap for small k, which does not affect the
upper bound. -/
private def liftCode (p e k x : ℕ) : ℕ × ℕ × ℕ :=
  (x % p, x % p ^ (e + 1) / p, x / p ^ (k - e))

/-- The lifting bound with the exact p-part of the Bézout constant.
For primes not dividing D it gives `rho F (p ^ k) ≤ rho F p`. -/
theorem root_lifting_at_prime {F A B : Polynomial ℤ} {D : ℤ}
    (hbez : A * F + B * F.derivative = C D) {p k e : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hn : ¬ (p : ℤ) ^ (e + 1) ∣ D) :
    rho F (p ^ k) ≤ rho F p * (p ^ e * p ^ e) := by
  let roots (q : ℕ) := (range q).filter (fun x : ℕ => (q : ℤ) ∣ F.eval (x : ℤ))
  have hcard : (roots (p ^ k)).card ≤
      (roots p ×ˢ (range (p ^ e) ×ˢ range (p ^ e))).card := by
    apply Finset.card_le_card_of_injOn (liftCode p e k)
    · intro x hx
      obtain ⟨hxlt, hxr⟩ := Finset.mem_filter.mp hx
      have hlo : x % p ^ (e + 1) / p < p ^ e := by
        apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
        rw [← pow_succ]
        exact Nat.mod_lt _ (Nat.pow_pos hp.pos)
      have hhi : x / p ^ (k - e) < p ^ e := by
        apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos hp.pos)).mpr
        rw [← pow_add]
        exact lt_of_lt_of_le (Finset.mem_range.mp hxlt) (Nat.pow_le_pow_right hp.pos (by omega))
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp.pos),
          root_reduce_mod (dvd_pow_self p (Nat.ne_of_gt hk)) hxr⟩,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlo, Finset.mem_range.mpr hhi⟩⟩
    · intro x hx y hy hxy
      have hxr := (Finset.mem_filter.mp hx).2
      have hyr := (Finset.mem_filter.mp hy).2
      simp only [liftCode, Prod.mk.injEq] at hxy
      have hlow : x % p ^ (e + 1) = y % p ^ (e + 1) := by
        apply eq_of_digits _ hxy.2.1
        have hd : p ∣ p ^ (e + 1) := dvd_pow_self p (by omega)
        rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd]
        exact hxy.1
      have hdiv : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (x : ℤ) - y :=
        Nat.modEq_iff_dvd.mp (show y ≡ x [MOD p ^ (e + 1)] from hlow.symm)
      rw [Int.natCast_pow] at hdiv hxr hyr
      have hclose := close_roots hbez hp hn hxr hyr hdiv
      rw [← Int.natCast_pow] at hclose
      exact eq_of_digits (Nat.modEq_iff_dvd.mpr hclose).symm hxy.2.2
  rw [Finset.card_product, Finset.card_product, Finset.card_range] at hcard
  exact hcard

/-- Uniform prime-power root bound. A valid constant is the square of
the absolute value of the nonzero constant in an integral Bézout identity. -/
theorem root_lifting (F : Polynomial ℤ)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    ∃ A : ℝ, 0 < A ∧ ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
      (rho F (p ^ k) : ℝ) ≤ A * (rho F p : ℝ) := by
  obtain ⟨D, hD, U, V, hbez⟩ := integral_bezout F hirr
  have hpos := Int.natAbs_pos.mpr hD
  refine ⟨(D.natAbs : ℝ) ^ 2, by positivity, ?_⟩
  intro p hp k hk
  let e := D.natAbs.factorization p
  have hn : ¬ (p : ℤ) ^ (e + 1) ∣ D := by
    rw [← Int.natCast_pow, Int.natCast_dvd]
    exact Nat.pow_succ_factorization_not_dvd hpos.ne' hp
  have hpD : p ^ e ≤ D.natAbs := Nat.le_of_dvd hpos (Nat.ordProj_dvd _ _)
  have h := (root_lifting_at_prime hbez hp hk hn).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul hpD hpD))
  rw [pow_two, mul_comm]
  exact_mod_cast h

end PrimeFactors
