import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Complete periods and the remainder interval in the proof of Lemma 3.4. -/

noncomputable section
namespace PrimeFactors
open Finset

/-- Moving a full period by one integer replaces its first term by an equal term. -/
private theorem shifted_period {p : ℕ} {V : ℤ → ℂ} (hper : Function.Periodic V (p : ℤ))
    (x : ℤ) : (∑ i ∈ range p, V (x + i)) = ∑ i ∈ range p, V (i : ℤ) := by
  have h : Function.Periodic (fun z : ℤ => ∑ i ∈ range p, V (z + i)) 1 := by
    intro z
    have hsum := (sum_range_succ' (fun i : ℕ => V (z + i)) p).symm.trans
      (sum_range_succ (fun i : ℕ => V (z + i)) p)
    simp only [Nat.cast_zero, add_zero, Nat.cast_succ, hper z] at hsum
    refine Eq.trans ?_ (add_right_cancel hsum)
    exact sum_congr rfl fun i _ => congrArg V (by omega)
  simpa using h.int_mul_eq x

/-- Split the integer interval into complete periods and fewer than p leftover terms.
The interval can be empty and its endpoints can be negative. -/
theorem completion_bound {L R : ℤ} {p : ℕ} {V : ℤ → ℂ} {C : ℝ}
    (hp : 0 < p) (hC : 0 ≤ C) (hv : ∀ t, ‖V t‖ ≤ 1) (hper : Function.Periodic V (p : ℤ))
    (hfull : ‖∑ i ∈ Finset.range p, V (i : ℤ)‖ ≤ C) :
    ‖∑ t ∈ Finset.Icc L R, V t‖ ≤ ((Finset.Icc L R).card : ℝ) / p * C + p := by
  let N := (Icc L R).card
  let W (i : ℕ) := V (L + i)
  have hreindex : (∑ t ∈ Icc L R, V t) = ∑ i ∈ range N, W i := by
    symm
    refine sum_nbij' (fun i => L + (i : ℤ)) (fun t => (t - L).toNat)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals
      intro i hi
      simp only [mem_Icc, mem_range, N, Int.card_Icc] at hi ⊢
      omega
  have hblocks (m : ℕ) : ‖∑ i ∈ range (m * p), W i‖ ≤ (m : ℝ) * C := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, sum_range_add, Nat.cast_succ, add_mul, one_mul]
      refine (norm_add_le _ _).trans (add_le_add ih ?_)
      unfold W
      simp only [Nat.cast_add, ← add_assoc]
      rw [shifted_period hper]
      exact hfull
  have hrem : ‖∑ i ∈ range (N % p), W (N / p * p + i)‖ ≤ (p : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ range (N % p), (1 : ℝ) := norm_sum_le_of_le _ (fun _ _ => hv _)
      _ = ((N % p : ℕ) : ℝ) := by simp
      _ ≤ _ := Nat.cast_le.mpr (Nat.mod_lt N hp).le
  have hdiv : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hp)]
    exact_mod_cast Nat.div_mul_le_self N p
  have hsplit : (∑ i ∈ range N, W i) =
      (∑ i ∈ range (N / p * p), W i) + ∑ i ∈ range (N % p), W (N / p * p + i) := by
    rw [← sum_range_add, Nat.div_add_mod']
  rw [hreindex, hsplit]
  exact (norm_add_le _ _).trans (add_le_add
    ((hblocks _).trans (mul_le_mul_of_nonneg_right hdiv hC)) hrem)

/-- A square-root bound for a complete sum saves B^0.24 on the normalized
interval sum when B^0.48 ≤ p ≤ B^0.52. -/
theorem normalized_completion {L R : ℤ} {p : ℕ} {V : ℤ → ℂ} {C B : ℝ}
    (hp : 0 < p) (hC : 0 ≤ C) (hB : 1 ≤ B)
    (hlo : B ^ (0.48 : ℝ) ≤ (p : ℝ)) (hhi : (p : ℝ) ≤ B ^ (0.52 : ℝ))
    (hJ : ((Finset.Icc L R).card : ℝ) ≤ 5 * B)
    (hv : ∀ t, ‖V t‖ ≤ 1) (hper : Function.Periodic V (p : ℤ))
    (hfull : ‖∑ i ∈ Finset.range p, V (i : ℤ)‖ ≤ C * Real.sqrt p) :
    ‖∑ t ∈ Finset.Icc L R, V t‖ / B ≤ (5*C+1) * B ^ (-0.24 : ℝ) := by
  have hb := zero_lt_one.trans_le hB
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hs := Real.sqrt_pos.mpr hp'
  have hroot : B ^ (0.24 : ℝ) ≤ Real.sqrt p := by
    apply Real.le_sqrt_of_sq_le
    rw [← Real.rpow_mul_natCast hb.le, show (0.24 : ℝ) * ((2 : ℕ) : ℝ) = 0.48 by norm_num]
    exact hlo
  have hrem : (p : ℝ) / B ≤ B ^ (-0.24 : ℝ) := by
    rw [div_le_iff₀ hb, ← Real.rpow_add_one hb.ne']
    exact hhi.trans (Real.rpow_le_rpow_of_exponent_le hB (by norm_num))
  have hw := completion_bound (L := L) (R := R) hp (by positivity) hv hper hfull
  calc
    _ ≤ ((5 * B) / p * (C * Real.sqrt p) + p) / B := by
      apply div_le_div_of_nonneg_right _ hb.le
      exact hw.trans (add_le_add (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hJ hp'.le) (by positivity)) le_rfl)
    _ = 5*C / Real.sqrt p + (p : ℝ) / B := by
      rw [add_div]
      congr 1
      field_simp
      rw [Real.sq_sqrt hp'.le, mul_comm]
    _ ≤ 5*C / B ^ (0.24 : ℝ) + B ^ (-0.24 : ℝ) :=
      add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) hroot) hrem
    _ = _ := by rw [Real.rpow_neg hb.le, div_eq_mul_inv, add_mul, one_mul]

end PrimeFactors
end
