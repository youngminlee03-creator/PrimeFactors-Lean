import PrimeFactors.IdealCount
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.PSeries

/-! Uniform control of primes above p via the fundamental identity. -/
noncomputable section
namespace PrimeFactors
open NumberField Ideal Real Finset Filter Topology
open scoped Classical nonZeroDivisors

variable (K : Type) [Field K] [NumberField K]

variable {p : ℕ}
abbrev inertiaAt (p : ℕ) (P : Ideal (𝓞 K)) := (Ideal.span {(p : ℤ)}).inertiaDeg P

theorem overPrime_properties (hp : p.Prime) {P : Ideal (𝓞 K)} (hP : P ∈ overPrime K p) :
    1 ≤ inertiaAt K p P ∧ absNorm P = p ^ inertiaAt K p P ∧
      1 ≤ ramificationIdx (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) P := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by simp [hp.ne_zero]
  have hP' : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := by
    rw [← coe_primesOverFinset h0]; exact hP
  haveI : P.IsPrime := hP'.1
  haveI : P.LiesOver (Ideal.span {(p : ℤ)}) := hP'.2
  refine ⟨Ideal.inertiaDeg_pos _ _, ?_, Nat.one_le_iff_ne_zero.mpr
    (Ideal.IsDedekindDomain.ramificationIdx_ne_zero_of_liesOver P h0)⟩
  simpa only [Int.natAbs_natCast] using Ideal.absNorm_eq_pow_inertiaDeg P
    (show Prime (p : ℤ) by simpa [Int.prime_iff_natAbs_prime] using hp)

theorem total_inertia (hp : p.Prime) :
    (∑ P ∈ overPrime K p, (inertiaAt K p P : ℝ)) ≤ (Module.finrank ℚ K : ℝ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by simp [hp.ne_zero]
  rw [← Ideal.sum_ramification_inertia (𝓞 K) ℚ K h0, Nat.cast_sum]
  apply sum_le_sum
  intro P hP
  exact Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (overPrime_properties K hp hP).2.2)

theorem degreeOne_le (hp : p.Prime) : (degreeOne K p : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
  refine le_trans ?_ (total_inertia K hp)
  rw [degreeOne, ← sum_boole]
  refine sum_le_sum fun P hP => ?_
  split
  · exact Nat.one_le_cast.mpr (overPrime_properties K hp hP).1
  · positivity

theorem degreeOne_log_le {x : ℝ} (hx : 0 ≤ x) :
    (∑ p ∈ primeThrough x, (degreeOne K p : ℝ) * log p) ≤
      (Module.finrank ℚ K : ℝ) * log 4 * x := by
  have ht := primorial_le_4_pow ⌊x⌋₊
  have he : ∑ p ∈ primeThrough x, log p = log (primorial ⌊x⌋₊) := by
    rw [← log_prod _ _ (fun p hp => (Nat.cast_pos.mpr ((mem_primeThrough hx).mp hp).1.pos).ne')]
    simp only [primorial, primeThrough, Nat.cast_prod]
  have hl : log (primorial ⌊x⌋₊) ≤ log 4 * x := by
    refine (log_le_log (Nat.cast_pos.mpr (primorial_pos _)) (Nat.cast_le.mpr ht)).trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hx) (log_nonneg (by norm_num))
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (he.le.trans hl) (Nat.cast_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
    (degreeOne_le K ((mem_primeThrough hx).mp hp).1) (log_natCast_nonneg _)

theorem log_square_sum_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Finset ℕ, (∀ n ∈ s, 1 ≤ n) →
      (∑ n ∈ s, log n / (n : ℝ) ^ 2) ≤ C := by
  have ha := (Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < (1.5 : ℝ))).mul_left 2
  refine ⟨∑' n : ℕ, 2 * (1 / (n : ℝ) ^ (1.5:ℝ)), tsum_nonneg (fun n => by positivity), ?_⟩
  intro s hs
  refine le_trans ?_ (ha.sum_le_tsum s (fun n _ => by positivity))
  apply sum_le_sum
  intro n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (hs n hn)
  refine (div_le_div_of_nonneg_right (log_le_rpow_div hn0.le
    (by norm_num : 0 < (0.5:ℝ))) (by positivity : (0 : ℝ) ≤ (n : ℝ)^2)).trans_eq ?_
  rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (0.5:ℝ) * (n : ℝ) ^ (1.5:ℝ) by
    rw [← rpow_add hn0, show (0.5:ℝ)+1.5= ((2:ℕ):ℝ) by norm_num, rpow_natCast]]
  field_simp
  ring

end PrimeFactors
