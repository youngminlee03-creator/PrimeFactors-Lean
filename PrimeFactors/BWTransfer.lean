import PrimeFactors.BWOrder

/-!
# Transfer of the auxiliary vanishing condition

After multiplying by the same unit to the power p−1, each monomial
acquires a common factor D^(p−1). The kernel condition then gives the
required order of vanishing in K[X].
-/

noncomputable section
namespace PrimeFactors.BW
open Polynomial Finset

private theorem step_power {S : Type*} [CommRing S] {n u d v : S}
    (h : n * u = d * v) {m k : ℕ} (hk : k ≤ m) :
    n ^ (m-k) * d ^ k * u ^ m = d ^ m * (v ^ (m-k) * u ^ k) := by
  have hu : u ^ m = u ^ (m-k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  have hd : d ^ m = d ^ (m-k) * d ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  calc
    _ = (n * u) ^ (m-k) * (d ^ k * u ^ k) := by rw [hu, mul_pow]; ring
    _ = _ := by rw [h, mul_pow, hd]; ring

theorem step_transfer {K : Type*} [Field K] {R V p M : ℕ} {z x : K}
    {N D L E : K[X]} {c : Ix R V p → K} {S : Type*} [CommRing S] (σ : K[X] →+* S)
    (hker : ∀ P : K[X], σ P = 0 → (X-C x)^M ∣ P)
    (hX : σ ((X-C z)^(R*p)) = σ (C (x-z^(R*p))))
    (hunit : IsUnit (σ (E * C (E.eval x))))
    (hrel : σ N * σ (E * C (E.eval x)) =
      σ D * σ (L * C (E.eval x) - E * C (L.eval x)))
    (hz : σ (∑ t : Ix R V p, c t • ((X-C z)^t.1.val * (C (x-z^(R*p)))^t.2.1.val *
      (L * C (E.eval x) - E * C (L.eval x))^(p-1-t.2.2.val) *
      (E * C (E.eval x))^t.2.2.val)) = 0) :
    (X-C x)^M ∣ ∑ t, c t • term z N D t := by
  apply hker
  apply (hunit.pow (p-1)).mul_left_eq_zero.mp
  refine Eq.trans ?_ ((congrArg (fun y => σ D ^ (p-1) * y) hz).trans (mul_zero _))
  dsimp only
  rw [_root_.map_sum, _root_.map_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have hp := step_power hrel (show t.2.2.val ≤ p-1 from Nat.le_sub_one_of_lt t.2.2.isLt)
  unfold term
  rw [smul_eq_C_mul, smul_eq_C_mul]
  simp only [_root_.map_mul, _root_.map_pow] at hX hp ⊢
  rw [hX]
  linear_combination σ (C (c t)) * σ (X - C z) ^ t.1.val *
    σ (C (x-z^(R*p))) ^ t.2.1.val * hp

end PrimeFactors.BW
