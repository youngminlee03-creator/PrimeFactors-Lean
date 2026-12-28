import PrimeFactors.SmallSharp

/-!
# Weighted sums over primes on geometric cutoffs

On each successive block the primorial bound controls the logarithmic
weights. The exponent 1/d − 1 reduces that block's contribution to a
constant times 2^k. Monotonicity then extends a bounded logarithmic
remainder from the cutoffs to every sufficiently large real argument.
-/

noncomputable section
namespace PrimeFactors
open Real Finset Filter

private theorem cube_chebyshev {x : ℝ} (hx : 0 ≤ x) :
    ∑ p ∈ primeThrough x, log p ≤ log 4 * x := by
  have he : ∑ p ∈ primeThrough x, log p = log (primorial ⌊x⌋₊) := by
    rw [← log_prod _ _ (fun p hp =>
      (Nat.cast_pos.mpr ((mem_primeThrough hx).mp hp).1.pos).ne')]
    simp only [primorial, primeThrough, Nat.cast_prod]
  rw [he]
  refine (log_le_log (Nat.cast_pos.mpr (primorial_pos _))
    (Nat.cast_le.mpr (primorial_le_4_pow _))).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le hx) (log_nonneg (by norm_num))

private theorem cube_block {d : ℕ} (hd : 1 ≤ d) {C t : ℝ} (hc : 1 ≤ C) (ht : 0 < t) :
    ∑ p ∈ primeThrough (C * (t*2)^d) \ primeThrough (C * t^d),
      log p * (p : ℝ)^((1 : ℝ) / d - 1) ≤ log 4 * C * 2^d * t := by
  have hd' : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hd0 := zero_lt_one.trans_le hd'
  have hc0 := zero_lt_one.trans_le hc
  have he : (1 : ℝ) / d - 1 ≤ 0 :=
    sub_nonpos.mpr ((div_le_iff₀ hd0).mpr (by simpa using hd'))
  have hcut : ((t^d) ^ ((1 : ℝ) / d - 1)) = t / t^d := by
    rw [rpow_sub (by positivity), rpow_one, ← rpow_natCast_mul ht.le,
      mul_one_div_cancel hd0.ne', rpow_one]
  calc
    _ ≤ ∑ p ∈ primeThrough (C * (t*2)^d) \ primeThrough (C * t^d), log p * (t/t^d) := by
      refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (log_natCast_nonneg p)
      obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
      have hpr := ((mem_primeThrough (by positivity)).mp hp).1
      have hlo : C * t^d ≤ p := le_of_not_ge fun h =>
        hp' ((mem_primeThrough (by positivity)).mpr ⟨hpr,h⟩)
      rw [← hcut]
      exact rpow_le_rpow_of_nonpos (by positivity)
        ((le_mul_of_one_le_left (by positivity) hc).trans hlo) he
    _ ≤ (log 4 * (C * (t*2)^d)) * (t/t^d) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg sdiff_subset
          (fun p _ _ => log_natCast_nonneg p)).trans (cube_chebyshev (by positivity)))
        (by positivity)
    _ = _ := by rw [mul_pow]; field_simp

theorem cube_prime_sum (d : ℕ) (hd : 1 ≤ d) {C : ℝ} (hc : 1 ≤ C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k : ℕ,
      (∑ p ∈ primeThrough (C * ((2 : ℝ)^k) ^ d), log p * (p : ℝ) ^ ((1 : ℝ) / d - 1)) ≤
        M * (2 : ℝ)^k := by
  let S := ∑ p ∈ primeThrough C, log p * (p : ℝ)^((1 : ℝ) / d - 1)
  let M := max 1 (max S (log 4 * C * 2^d))
  have hS : S ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM : log 4 * C * 2^d ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hc0 := zero_lt_one.trans_le hc
  refine ⟨M, le_max_left _ _, ?_⟩
  intro k
  induction k with
  | zero => simpa only [pow_zero, one_pow, mul_one] using hS
  | succ k ih =>
    have hsub : primeThrough (C * ((2 : ℝ)^k)^d) ⊆ primeThrough (C * ((2 : ℝ)^(k+1))^d) := by
      intro p hp
      obtain ⟨hp,hle⟩ := (mem_primeThrough (by positivity)).mp hp
      refine (mem_primeThrough (by positivity)).mpr ⟨hp,hle.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) _) hc0.le
    rw [← sum_sdiff hsub, pow_succ (2 : ℝ) k]
    refine (add_le_add (cube_block hd hc (by positivity)) ih).trans ?_
    rw [show M * (2^k * 2) = M * 2^k + M * 2^k by ring]
    exact add_le_add (mul_le_mul_of_nonneg_right hM (by positivity)) le_rfl

theorem dyadic_interpolate {f : ℝ → ℝ} (hm : MonotoneOn f (Set.Ici 1))
    {d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hc : 1 ≤ C)
    (hb : ∃ B : ℝ, ∀ k : ℕ,
      |f (C * ((2 : ℝ)^k)^d) - log (C * ((2 : ℝ)^k)^d)| ≤ B) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ y : ℝ in atTop, |f y - log y| ≤ A := by
  obtain ⟨B,hB⟩ := hb
  have hB0 := (abs_nonneg _).trans (hB 0)
  have hc0 := zero_lt_one.trans_le hc
  have hbase : (1 : ℝ) < 2^d := one_lt_pow₀ (by norm_num) (by omega)
  have hcut (k : ℕ) : ((2 : ℝ)^d)^k = ((2 : ℝ)^k)^d := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  refine ⟨B + log ((2 : ℝ)^d), add_pos_of_nonneg_of_pos hB0 (log_pos hbase), ?_⟩
  filter_upwards [eventually_ge_atTop C] with y hy
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div hc0).mpr hy) hbase
  have hlo : C * ((2 : ℝ)^k)^d ≤ y := by
    rw [← hcut, mul_comm]
    exact (le_div_iff₀ hc0).mp hk
  have hhi : y ≤ C * ((2 : ℝ)^(k+1))^d := by
    rw [← hcut, mul_comm]
    exact ((div_lt_iff₀ hc0).mp hk').le
  have h₁ : 1 ≤ C * ((2 : ℝ)^k)^d := one_le_mul_of_one_le_of_one_le hc
    (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  have hy' := hc.trans hy
  have hlog : log (C * ((2 : ℝ)^(k+1))^d) =
      log (C * ((2 : ℝ)^k)^d) + log ((2 : ℝ)^d) := by
    rw [pow_succ, mul_pow, ← mul_assoc, log_mul (by positivity) (by positivity)]
  rw [abs_sub_le_iff]
  constructor
  · linarith only [hm hy' (hy'.trans hhi) hhi, log_le_log (zero_lt_one.trans_le h₁) hlo,
      (abs_sub_le_iff.mp (hB (k+1))).1, hlog]
  · linarith only [hm h₁ hy' hlo, log_le_log (zero_lt_one.trans_le hy') hhi,
      (abs_sub_le_iff.mp (hB k)).2, hlog]

end PrimeFactors
