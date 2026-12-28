import PrimeFactors.Density
import PrimeFactors.LogSum

/-! §4. The improved bound for the number of large factors and its use
in the pointwise logarithmic inequality. -/
noncomputable section
namespace PrimeFactors
open Real
open scoped Classical

/-- At a positive weight at least log Y comes from small primes, so at
most d-2 prime factors above Y can remain, counted with multiplicity. -/
theorem count_with_weight {m d : ℕ} {Y w : ℝ} (hm : 0 < m) (hY : 1 < Y)
    (hsize : log m < (d : ℝ) * log Y) (hw : w ≤ 1)
    (hit : 0 < w → log Y ≤ small m Y) :
    (largeCount m Y : ℝ) + w ≤ (d : ℝ) - 1 := by
  have hl := log_pos hY
  have hmul := (log_lower hm (show 0 < Y by linarith)).trans_lt hsize
  by_cases hp : 0 < w
  · have hlt : ((largeCount m Y : ℝ) + 1) * log Y < (d : ℝ) * log Y := by
      linarith [hit hp]
    have hc : largeCount m Y + 1 < d := by
      exact_mod_cast (lt_of_mul_lt_mul_right hlt hl.le)
    have hc' : (largeCount m Y : ℝ) + 1 + 1 ≤ (d : ℝ) := by
      exact_mod_cast (show largeCount m Y + 1 + 1 ≤ d by omega)
    linarith
  · have hlt : (largeCount m Y : ℝ) * log Y < (d : ℝ) * log Y := by
      linarith [small_nonneg m Y]
    have hc : largeCount m Y < d := by
      exact_mod_cast (lt_of_mul_lt_mul_right hlt hl.le)
    have hc' : (largeCount m Y : ℝ) + 1 ≤ (d : ℝ) := by
      exact_mod_cast (show largeCount m Y + 1 ≤ d by omega)
    linarith

def loss (d : ℕ) (C : ℝ) : ℝ :=
  log C + (d : ℝ) * (1 + epsilon d) * log 2

/-- The normalized pair count is a weight between 0 and 1. No disjointness
assumption on the two sets A and B from the paper is needed. -/
theorem pointwise {d m n : ℕ} {C X w : ℝ} (hd : 2 ≤ d) (hC : 1 < C) (hx : 1 < X)
    (hn : X < (n : ℝ)) (hn' : (n : ℝ) ≤ 2 * X)
    (hm : 0 < m) (hlo : (d : ℝ) * log X - log C ≤ log m)
    (hhi : log m < (d : ℝ) * log (C * X)) (hw0 : 0 ≤ w) (hw : w ≤ 1)
    (hit : 0 < w → log (C * X) ≤ small m (C * X)) :
    (1 - tau d) * log X + w * log X ≤ small m (C * X) +
      (if Good (epsilon d) n m then (1 : ℝ) else 0) * log X + loss d C := by
  have he := epsilon_pos hd
  have ht := tau_pos hd
  have hl := log_pos hx
  have hc := log_pos hC
  have h2 := log_pos (show (1 : ℝ) < 2 by norm_num)
  have hx0 : 0 < X := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hcx : X ≤ C * X := le_mul_of_one_le_left hx0.le hC.le
  by_cases hb : Good (epsilon d) n m
  · rw [if_pos hb]
    have hL : w * log X ≤ small m (C * X) := by
      by_cases hp : 0 < w
      · exact (mul_le_of_le_one_left hl.le hw).trans ((log_le_log hx0 hcx).trans (hit hp))
      · rw [show w = 0 by linarith, zero_mul]
        exact small_nonneg _ _
    have hK : 0 ≤ loss d C := by unfold loss; positivity
    linarith [mul_pos ht hl]
  · rw [if_neg hb, zero_mul, add_zero]
    have hup : ∀ p ∈ m.primeFactors, log p ≤ (1 + epsilon d) * (log X + log 2) := by
      intro p hp
      obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
      have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
      have hbound : (p : ℝ) ≤ (n : ℝ) ^ (1 + epsilon d) :=
        le_of_not_gt (fun h => hb ⟨p, hpp, hpd, h⟩)
      calc
        _ ≤ log ((n : ℝ) ^ (1 + epsilon d)) := log_le_log hp0 hbound
        _ = (1 + epsilon d) * log n := log_rpow hn0 _
        _ ≤ (1 + epsilon d) * log (2 * X) :=
          mul_le_mul_of_nonneg_left (log_le_log hn0 hn') (by positivity)
        _ = _ := by rw [log_mul (by norm_num) hx0.ne', add_comm (log 2)]
    have hlog := log_upper (Y := C*X) hm hup
    have hnlarge := count_with_weight hm (hx.trans_le hcx) hhi hw hit
    let k : ℝ := largeCount m (C*X)
    have hk : k + w ≤ (d : ℝ) - 1 := hnlarge
    have hk1 : k ≤ (d : ℝ) - 1 := by linarith
    have hk2 : k ≤ (d : ℝ) := by linarith
    have h₁ := mul_le_mul_of_nonneg_right hk hl.le
    have h₂ := mul_le_mul_of_nonneg_right hk1 (mul_pos he hl).le
    have h₃ := mul_le_mul_of_nonneg_right hk2 (show 0 ≤ (1+epsilon d)*log 2 by positivity)
    unfold tau loss
    dsimp [k] at h₁ h₂ h₃
    linarith only [h₁, h₂, h₃, hlog, hlo]

end PrimeFactors
