import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Growth estimates in the proof of Theorem 1.1.
The leading coefficient can have either sign. The threshold is uniform
for all integers in the interval, with real endpoints.
-/

namespace PrimeFactors

open Filter

private lemma abs_eval_cast (F : Polynomial ℤ) (n : ℕ) :
    ((F.eval (n : ℤ)).natAbs : ℝ) = |(F.map (Int.castRingHom ℝ)).eval (n : ℝ)| := by
  have hn : (n : ℝ) = Int.castRingHom ℝ (n : ℤ) := by simp
  rw [Int.cast_natAbs, Int.cast_abs, hn, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  rfl

/-- A single constant controls the size and logarithm of the polynomial
throughout the interval `(X, 2X]` for all sufficiently large real `X`. -/
theorem polynomial_growth (F : Polynomial ℤ) (d : ℕ) (hd : 2 ≤ d) (hdeg : F.natDegree = d) :
    ∃ C : ℝ, 1 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X →
      let m := (F.eval (n : ℤ)).natAbs
      0 < m ∧ (m : ℝ) ≤ X ^ (d+1) ∧
        (d : ℝ) * Real.log X - Real.log C ≤ Real.log (m : ℝ) ∧
        Real.log (m : ℝ) < (d : ℝ) * Real.log (C*X) := by
  let P := F.map (Int.castRingHom ℝ)
  have hl : F.leadingCoeff ≠ 0 := by
    apply Polynomial.leadingCoeff_ne_zero.mpr
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  have hl' : Int.castRingHom ℝ F.leadingCoeff ≠ 0 := Int.cast_ne_zero.mpr hl
  have hP : P.natDegree = d :=
    (Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hl').trans hdeg
  let A := |P.leadingCoeff|
  have hA : 1 ≤ A := by
    change 1 ≤ |(F.map (Int.castRingHom ℝ)).leadingCoeff|
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hl']
    simpa only [Int.cast_abs] using
      (Int.cast_one_le_of_pos (R := ℝ) (abs_pos.mpr hl))
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  let C := 2 * A * 2 ^ d + 2
  have hC : 2 ≤ C := le_add_of_nonneg_left (by positivity)
  have hC1 : 1 < C := one_lt_two.trans_le hC
  have hC0 : 0 < C := zero_lt_one.trans hC1
  obtain ⟨φ, hφ, he⟩ := P.isEquivalent_atTop_lead.exists_eq_mul
  obtain ⟨R, hR⟩ := eventually_atTop.1
    (he.and ((hφ.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)).and
      (hφ.eventually_lt_const one_lt_two)))
  refine ⟨C, hC1, ?_⟩
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop C] with X hRX hCX
  intro n hn hn'
  let m := (F.eval (n : ℤ)).natAbs
  have hX : 0 < X := hC0.trans_le hCX
  have hn0 : 0 < (n : ℝ) := hX.trans hn
  obtain ⟨heval, hlo, hhi⟩ := hR n (hRX.trans hn.le)
  have hφ0 : 0 < φ n := lt_trans (by norm_num) hlo
  change P.eval (n : ℝ) = φ n * (P.leadingCoeff * (n : ℝ) ^ P.natDegree) at heval
  have hm : (m : ℝ) = φ n * A * (n : ℝ) ^ d := by
    rw [abs_eval_cast, heval, hP, abs_mul, abs_of_pos hφ0, abs_mul,
      abs_of_pos (pow_pos hn0 d), ← mul_assoc]
  have hm0 : 0 < (m : ℝ) := by rw [hm]; positivity
  have lower : X ^ d / C ≤ (m : ℝ) := by
    calc
      X ^ d / C ≤ X ^ d / 2 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_two hC
      _ = 1 / 2 * 1 * X ^ d := by ring
      _ ≤ φ n * A * (n : ℝ) ^ d := by gcongr
      _ = (m : ℝ) := hm.symm
  have upper : (m : ℝ) < C * X ^ d := by
    calc
      (m : ℝ) = φ n * A * (n : ℝ) ^ d := hm
      _ ≤ 2 * A * (2 * X) ^ d := by gcongr
      _ = (2 * A * 2 ^ d) * X ^ d := by rw [mul_pow, ← mul_assoc]
      _ < C * X ^ d := mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_two)
        (pow_pos hX d)
  refine ⟨Nat.cast_pos.mp hm0, ?_, ?_, ?_⟩
  · rw [pow_succ, mul_comm]
    exact upper.le.trans (mul_le_mul_of_nonneg_right hCX (pow_pos hX d).le)
  · rw [← Real.log_pow, ← Real.log_div (pow_pos hX d).ne' hC0.ne']
    exact Real.log_le_log (by positivity) lower
  · rw [← Real.log_pow, mul_pow]
    exact Real.log_lt_log hm0 (upper.trans_le
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hC1.le (by omega : d ≠ 0)) (pow_pos hX d).le))

end PrimeFactors
