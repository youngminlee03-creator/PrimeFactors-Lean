import Mathlib.FieldTheory.RatFunc.Basic

/-!
# The Artin–Schreier obstruction

A reduced expression for T^p − T has denominator of degree divisible by p.
This excludes the exceptional fractions in the complete-sum estimate.
-/

namespace PrimeFactors
open Polynomial

theorem fraction_not_artin_schreier {K : Type} [Field K] {p : ℕ} (hp : 2 ≤ p)
    {A B : Polynomial K} (hb : B.Monic) (hcop : IsCoprime A B)
    (hdeg : 2 ≤ B.natDegree) (hlt : B.natDegree < p) (T : RatFunc K) :
    (algebraMap (Polynomial K) (RatFunc K) A) / (algebraMap (Polynomial K) (RatFunc K) B)
      ≠ T ^ p - T := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hp
  let N := T.num
  let D := T.denom
  let S := N ^ (n+2) - N * D ^ (n+1)
  let f := algebraMap (Polynomial K) (RatFunc K)
  have hND : IsCoprime N D := T.isCoprime_num_denom
  have hSD : IsCoprime S (D ^ (n+2)) := by
    apply IsCoprime.pow_right
    have he : S = N ^ (n+2) + D * (-(N * D ^ n)) := by
      unfold S
      rw [pow_succ D n]
      ring
    rw [he]
    exact hND.pow_left.add_mul_left_left _
  have hD : D ≠ 0 := T.denom_ne_zero
  have hd : f D ≠ 0 := RatFunc.algebraMap_ne_zero hD
  have he : T ^ (n+2) - T = f S / f (D ^ (n+2)) := by
    have hT : f N / f D = T := T.num_div_denom
    unfold S
    rw [map_sub, map_pow, map_mul, map_pow, map_pow, ← hT, div_pow, sub_div,
      pow_succ' (f D) (n+1), mul_div_mul_right _ _ (pow_ne_zero (n+1) hd)]
  intro h
  have hcross : A * D ^ (n+2) = S * B := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_mul]
    exact (div_eq_div_iff (RatFunc.algebraMap_ne_zero hb.ne_zero)
      (RatFunc.algebraMap_ne_zero (pow_ne_zero _ hD))).mp (h.trans he)
  have hbD : B ∣ D ^ (n+2) := hcop.symm.dvd_of_dvd_mul_left
    (by rw [hcross]; exact dvd_mul_left _ _)
  have hDb : D ^ (n+2) ∣ B := hSD.symm.dvd_of_dvd_mul_left
    (by rw [← hcross]; exact dvd_mul_left _ _)
  have hdegree : B.natDegree = (n+2) * D.natDegree := by
    rw [← natDegree_pow]
    exact le_antisymm (natDegree_le_of_dvd hbD (pow_ne_zero _ hD))
      (natDegree_le_of_dvd hDb hb.ne_zero)
  by_cases hz : D.natDegree = 0
  · rw [hdegree, hz, mul_zero] at hdeg
    exact (by decide : ¬ 2 ≤ (0 : ℕ)) hdeg
  · rw [hdegree] at hlt
    exact hlt.not_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz))

end PrimeFactors
