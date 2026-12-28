import PrimeFactors.Mean

/-! Counts in residue classes and the exact prime-power expansion used in §4. -/

noncomputable section
namespace PrimeFactors
open Finset

def hits (F : Polynomial ℤ) (q : ℕ) (X : ℝ) : ℝ :=
  ((window X).filter (fun n => q ∣ value F n)).card

theorem dvd_value (F : Polynomial ℤ) (q n : ℕ) :
    q ∣ value F n ↔ (q : ℤ) ∣ F.eval (n : ℤ) := by
  rw [value, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]

private def flag (F : Polynomial ℤ) (q n : ℕ) : ℝ := if q ∣ value F n then 1 else 0

private theorem flag_periodic (F : Polynomial ℤ) (q : ℕ) :
    Function.Periodic (flag F q) q := by
  intro n
  have hd := Polynomial.sub_dvd_eval_sub ((n + q : ℕ) : ℤ) (n : ℤ) F
  rw [Nat.cast_add, add_sub_cancel_left] at hd
  have he : (q : ℤ) ∣ F.eval ((n : ℤ) + q) ↔ (q : ℤ) ∣ F.eval (n : ℤ) :=
    ⟨fun h => (dvd_sub_right h).mp hd, fun h => (dvd_sub_left h).mp hd⟩
  simp only [flag, dvd_value, Nat.cast_add, he]

/-- Each complete block of length q contributes precisely ρ(q). -/
private theorem full_blocks (F : Polynomial ℤ) (q m : ℕ) :
    (∑ n ∈ range (m * q), flag F q n) = (m : ℝ) * rho F q := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (∑ n ∈ range q, flag F q n) = (rho F q : ℝ) := by
      simp only [flag, dvd_value, sum_boole, rho]
    rw [Nat.succ_mul, add_comm (m * q), sum_range_add, h]
    have hp (n : ℕ) : flag F q (q + n) = flag F q n := by
      rw [add_comm]
      exact flag_periodic F q n
    simp_rw [hp, ih, Nat.cast_succ]
    ring

private theorem prefix_bound (F : Polynomial ℤ) (q N : ℕ) (hq : 0 < q) :
    |(∑ n ∈ range N, flag F q n) - (N : ℝ) * ((rho F q : ℝ) / q)| ≤ rho F q := by
  have hmono : Monotone (fun M => ∑ n ∈ range M, flag F q n) := by
    intro a b hab
    refine sum_le_sum_of_subset_of_nonneg (range_mono hab) (fun n _ _ => ?_)
    unfold flag
    split <;> norm_num
  let a := N / q
  have hlo : a * q ≤ N := Nat.div_mul_le_self N q
  have hhi : N ≤ (a + 1) * q := by
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ N hq).le
  have h₁ := hmono hlo
  have h₂ := hmono hhi
  simp only [full_blocks, Nat.cast_add, Nat.cast_one] at h₁ h₂
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have h₃ : (a : ℝ) * rho F q ≤ (N : ℝ) * ((rho F q : ℝ) / q) := by
    rw [← mul_div_assoc, le_div_iff₀ hq', mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) (Nat.cast_nonneg _)
  have h₄ : (N : ℝ) * ((rho F q : ℝ) / q) ≤ ((a : ℝ) + 1) * rho F q := by
    rw [← mul_div_assoc, div_le_iff₀ hq', mul_right_comm ((a : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) (Nat.cast_nonneg _)
  apply abs_le.mpr
  constructor <;> linarith only [h₁, h₂, h₃, h₄]

/-- Two incomplete periods and the rounding of the real interval endpoints
each contribute at most ρ(q) to the absolute discrepancy. -/
theorem hits_bound (F : Polynomial ℤ) (q : ℕ) (X : ℝ) (hq : 0 < q) (hx : 1 < X) :
    |hits F q X - X * (rho F q : ℝ) / q| ≤ 3 * (rho F q : ℝ) := by
  let a := ⌊X⌋₊ + 1
  let b := ⌊2 * X⌋₊ + 1
  have hab : a ≤ b := Nat.add_le_add_right (Nat.floor_mono (show X ≤ 2*X by linarith)) _
  have hw : window X = Ico a b := by
    ext n
    simp only [window, mem_Ioc, mem_Ico, a, b]
    omega
  have hc := window_bounds (zero_lt_one.trans hx).le
  rw [hw, Nat.card_Ico, Nat.cast_sub hab] at hc
  have r₀ : 0 ≤ (rho F q : ℝ) / q := by positivity
  have r₁ : (rho F q : ℝ) / q ≤ rho F q :=
    div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ q from hq))
  have h₁ := mul_le_mul_of_nonneg_right hc.1 r₀
  have h₂ := mul_le_mul_of_nonneg_right hc.2 r₀
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp (prefix_bound F q a hq)
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp (prefix_bound F q b hq)
  rw [hits, ← sum_boole, hw, sum_Ico_eq_sub _ hab, mul_div_assoc]
  change |(∑ n ∈ range b, flag F q n) - (∑ n ∈ range a, flag F q n) -
    X * ((rho F q : ℝ) / q)| ≤ _
  apply abs_le.mpr
  constructor <;> linarith only [ha₁, ha₂, hb₁, hb₂, h₁, h₂, r₁]

private theorem small_as_primes (m : ℕ) (Y : ℝ) :
    small m Y = ∑ p ∈ (range (⌊Y⌋₊ + 1)).filter Nat.Prime,
      (m.factorization p : ℝ) * Real.log p := by
  have hcut (p : ℕ) (hp : p.Prime) : p ≤ ⌊Y⌋₊ ↔ (p : ℝ) ≤ Y := by
    by_cases hy : 0 ≤ Y
    · exact Nat.le_floor_iff hy
    · rw [Nat.floor_of_nonpos (le_of_not_ge hy)]
      exact iff_of_false (not_le.mpr hp.pos)
        (not_le.mpr ((lt_of_not_ge hy).trans_le (Nat.cast_nonneg p)))
  rw [small, ← sum_filter]
  apply sum_subset
  · intro p hp
    obtain ⟨hmem, hlo⟩ := mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hmem
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((hcut p hprime).mpr hlo)), hprime⟩
  · intro p hp hn
    obtain ⟨hr, hprime⟩ := mem_filter.mp hp
    have hle := (hcut p hprime).mp (Nat.le_of_lt_succ (mem_range.mp hr))
    have hzero : m.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      rw [Nat.support_factorization]
      exact fun h => hn (mem_filter.mpr ⟨h, hle⟩)
    simp [hzero]

/-- Exact interchange of the sums over n, primes p and powers p^k. The cutoff
K works for all p because p ≥ 2 and the polynomial values are below 2^K. -/
theorem small_sum_eq (F : Polynomial ℤ) (X Y : ℝ) (K : ℕ)
    (hg : ∀ n ∈ window X, 0 < value F n ∧ value F n < 2 ^ K) :
    (∑ n ∈ window X, small (value F n) Y) =
      ∑ p ∈ (Finset.range (⌊Y⌋₊ + 1)).filter Nat.Prime,
        ∑ k ∈ Finset.Icc 1 K, hits F (p^k) X * Real.log p := by
  simp_rw [small_as_primes]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have hprime := (mem_filter.mp hp).2
  simp_rw [hits, ← sum_boole]
  rw [← sum_mul, ← sum_mul, sum_comm]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨h0, hlt⟩ := hg n hn
  have hle := hlt.le.trans (Nat.pow_le_pow_left hprime.two_le K)
  rw [sum_boole, Nat.factorization_eq_card_pow_dvd _ hprime,
    Nat.Ico_filter_pow_dvd_eq hprime h0.ne' hle]

end PrimeFactors
end
