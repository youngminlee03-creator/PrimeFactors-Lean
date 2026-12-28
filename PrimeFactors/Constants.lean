import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Constants in Theorem 1.1, Proposition 2.1 and Lemma 3.4. -/
noncomputable section
namespace PrimeFactors

def scale (d : ℕ) := d ^ 2 + d + 2
def width (d : ℕ) := d * (d - 1) + 2
def denom (d : ℕ) : ℝ := 80 * (scale d : ℝ) * 4 ^ width d
def delta (d : ℕ) : ℝ := 1 / denom d
def cap (d : ℕ) : ℝ := 2 ^ (scale d * (d + 1))
def meanCoeff (d : ℕ) : ℝ :=
  (Real.log ((1 + 2 * delta d) / (1 + delta d))) ^ (width d + 1) /
    (width d).factorial

/-- The expression displayed in the statement of Theorem 1.1. -/
def epsilon (d : ℕ) : ℝ :=
  1 / (8 * ((d : ℝ) - 1) * (width d).factorial * cap d) *
  (Real.log (1 + 1 / (denom d + 1))) ^ (width d + 1)

def tau (d : ℕ) : ℝ := ((d : ℝ) - 1) * epsilon d
def proportion (d : ℕ) : ℝ := 6 * tau d

theorem scale_pos (d : ℕ) : 0 < scale d := by unfold scale; omega
theorem scale_pos_cast (d : ℕ) : 0 < (scale d : ℝ) := by exact_mod_cast scale_pos d
theorem cap_pos (d : ℕ) : 0 < cap d := by unfold cap; positivity
theorem denom_pos (d : ℕ) : 0 < denom d := by
  have := scale_pos_cast d
  unfold denom
  positivity

theorem delta_pos (d : ℕ) : 0 < delta d := one_div_pos.mpr (denom_pos d)

theorem width_scale {d : ℕ} (hd : 2 ≤ d) :
    (width d : ℝ) + 2 * d = (scale d : ℝ) := by
  unfold width scale
  push_cast [Nat.cast_sub (show 1 ≤ d by omega)]
  ring

theorem epsilon_pos {d : ℕ} (hd : 2 ≤ d) : 0 < epsilon d := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hl : 0 < Real.log (1 + 1 / (denom d + 1)) :=
    Real.log_pos (lt_add_of_pos_right _ (one_div_pos.mpr (by linarith [denom_pos d])))
  have hf := Nat.factorial_pos (width d)
  have hc := cap_pos d
  have hd0 := sub_pos.mpr hd'
  unfold epsilon
  exact mul_pos (one_div_pos.mpr (mul_pos (mul_pos (mul_pos (by norm_num) hd0)
    (Nat.cast_pos.mpr hf)) hc)) (pow_pos hl _)

theorem tau_pos {d : ℕ} (hd : 2 ≤ d) : 0 < tau d := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  exact mul_pos (sub_pos.mpr hd') (epsilon_pos hd)

theorem proportion_pos {d : ℕ} (hd : 2 ≤ d) : 0 < proportion d :=
  mul_pos (by norm_num) (tau_pos hd)

theorem ratio_identity (d : ℕ) :
    (1 + 2 * delta d) / (1 + delta d) = 1 + 1 / (denom d + 1) := by
  have := denom_pos d
  unfold delta
  field_simp
  ring

theorem meanCoeff_eq {d : ℕ} (hd : 2 ≤ d) :
    meanCoeff d / cap d = 8 * tau d := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hm : (d : ℝ) - 1 ≠ 0 := by linarith
  have hc := cap_pos d
  have hf := Nat.factorial_pos (width d)
  unfold meanCoeff tau epsilon
  rw [ratio_identity]
  field_simp

/-- Last exponent comparison in the correlation estimate, for arbitrary k. -/
theorem correlation_exponent (d k : ℕ) (hk : k ≤ 2 * (d * (d - 1)) + 3) :
    16 * (scale d : ℝ) * delta d ≤ 1 / (10 * (2 : ℝ) ^ k) := by
  have hs := scale_pos_cast d
  have he : (2 : ℝ) ^ (2 * (d * (d - 1)) + 3) = 4 ^ (d * (d - 1)) * 8 := by
    rw [pow_add, pow_mul]; norm_num
  calc
    _ = 1 / (10 * (2 : ℝ) ^ (2 * (d * (d - 1)) + 3)) := by
      rw [he]
      unfold delta denom width
      rw [pow_add]
      field_simp
      ring
    _ ≤ _ := by gcongr; norm_num

end PrimeFactors
