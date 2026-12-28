import PrimeFactors.CubeConvolution
import PrimeFactors.CubeSum

/-! Isolate first powers of degree-one primes in the cube average. -/
noncomputable section
namespace PrimeFactors
open NumberField Ideal Real Finset Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def cubePrimeError (w : Ideal (𝓞 K) → ℝ) (L p : ℕ) (P : Ideal (𝓞 K)) :=
  (∑ k ∈ Icc 1 L, log (absNorm P) * w (P ^ k)) -
    (if inertiaAt K p P = 1 then log p / p else 0)

theorem cube_prime_error {L p : ℕ} {w : Ideal (𝓞 K) → ℝ} {M e : ℝ}
    (hM : 1 ≤ M) (he : 0 ≤ e)
    (ha : ∀ J : Ideal (𝓞 K), J ≠ ⊥ → 0 ≤ w J ∧ w J ≤ M / (absNorm J : ℝ))
    (hL : 1 ≤ L) (hp : p.Prime) {P : Ideal (𝓞 K)} (hP : P ∈ overPrime K p)
    (hw : inertiaAt K p P = 1 → |w P - 1 / (p : ℝ)| ≤ e) :
    |cubePrimeError w L p P| ≤
      (inertiaAt K p P : ℝ) * (log p * e + log p / (p:ℝ)^2 * (3*M)) := by
  obtain ⟨hf,heq,_⟩ := overPrime_properties K hp hP
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hl := log_natCast_nonneg p
  have hM0 := zero_lt_one.trans_le hM
  have hne := ((over_iff_under hp).mp hP).1.ne_zero
  have hq : (p : ℝ) ≤ absNorm P := by
    rw [heq, Nat.cast_pow]
    exact le_self_pow₀ (by linarith) (by omega)
  have hq0 := hp0.trans_le hq
  have htail : (∑ k ∈ Ico 2 (L+1), w (P^k)) ≤ M / (p:ℝ)^2 * 2 := by
    rw [sum_Ico_eq_sum_range]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_geometric_two_le (L+1-2))
      (by positivity : 0 ≤ M/(p:ℝ)^2))
    rw [mul_sum]
    refine sum_le_sum fun i _ => (ha _ (pow_ne_zero _ hne)).2.trans ?_
    rw [map_pow, Nat.cast_pow]
    refine (div_le_div_of_nonneg_left hM0.le (by positivity)
      (pow_le_pow_left₀ hp0.le hq _)).trans ?_
    rw [pow_add, ← div_div, div_eq_mul_one_div (M/(p:ℝ)^2), ← one_div_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2) _)
      (by positivity)
  have ht0 : 0 ≤ ∑ k ∈ Ico 2 (L+1), w (P ^ k) :=
    sum_nonneg fun i _ => (ha _ (pow_ne_zero i hne)).1
  rw [cubePrimeError, heq, Nat.cast_pow, log_pow, ← mul_sum,
    ← Ico_add_one_right_eq_Icc, sum_eq_sum_Ico_succ_bot (by omega : 1 < L+1), pow_one]
  by_cases hf1 : inertiaAt K p P = 1
  · rw [if_pos hf1, hf1, Nat.cast_one, one_mul, one_mul,
      show log p * (w P + ∑ k ∈ Ico 2 (L + 1), w (P ^ k)) - log p / p =
        log p * ((w P - 1 / (p : ℝ)) + ∑ k ∈ Ico 2 (L + 1), w (P ^ k)) by ring,
      abs_mul, abs_of_nonneg hl]
    have hh := abs_add_le (w P - 1 / (p : ℝ)) (∑ k ∈ Ico 2 (L + 1), w (P ^ k))
    rw [abs_of_nonneg ht0] at hh
    refine (mul_le_mul_of_nonneg_left (hh.trans (add_le_add (hw hf1) htail)) hl).trans ?_
    have hnn : 0 ≤ log p * (M / (p:ℝ)^2) := by positivity
    linear_combination hnn
  · have hpq : (p : ℝ)^2 ≤ absNorm P := by
      rw [heq, Nat.cast_pow]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have hfirst := (ha P hne).2.trans
      (div_le_div_of_nonneg_left hM0.le (by positivity) hpq)
    rw [if_neg hf1, sub_zero, abs_of_nonneg (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) hl) (add_nonneg (ha _ hne).1 ht0)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_left (add_le_add hfirst htail) hl).trans ?_
    exact le_trans (le_of_eq (by ring : log p * (M / (p:ℝ)^2 + M / (p:ℝ)^2 * 2) =
      log p / (p:ℝ)^2 * (3 * M))) (le_add_of_nonneg_left (by positivity))

end PrimeFactors
