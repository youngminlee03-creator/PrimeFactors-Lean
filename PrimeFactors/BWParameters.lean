import PrimeFactors.BWBase

/-! Choosing integer parameters in the auxiliary-polynomial estimate.
The trivial bound controls the extra unit in t + 1, so division by t
is unnecessary even in the small-field case t = 0. -/

namespace PrimeFactors.BW
open Real

private theorem dimension_room {p d R t : ℕ} (hp : 2 ≤ p) (ht : 0 < t)
    (hlo : t * t * (4 + 2*p*p*d) ≤ R) :
    p*t * (R + (t+1) + p * (2 * (p*t*d)) + 1) < R * ((t+1) * p) := by
  have h1 : t ≤ t * t := Nat.le_mul_of_pos_right t ht
  have h2 : t * (t + 2 + 2*p*p*t*d) < R := by
    apply lt_of_lt_of_le _ hlo
    nlinarith only [ht, h1]
  have h3 := Nat.mul_lt_mul_of_pos_left h2 (show 0 < p by omega)
  linarith only [h3]

private theorem sqrt_bound {p R t A : ℕ} (hp : 2 ≤ p) (hr : 0 < R) (ha : 1 ≤ A)
    (hlo : t * t * A ≤ R) (hhi : R < (t+1) * (t+1) * A) :
    (R : ℝ) ≤ 2 * A * Real.sqrt ((R : ℝ) * p) * (t+1 : ℝ) := by
  have ht : t * t ≤ R * p :=
    ((Nat.le_mul_of_pos_right _ ha).trans hlo).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hu : (t : ℝ) ≤ Real.sqrt ((R : ℝ) * p) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast ht
  have h1 : 1 ≤ Real.sqrt ((R : ℝ) * p) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast (show 1 ≤ R * p from Nat.mul_pos hr (by omega))
  have ht' : (t : ℝ) + 1 ≤ 2 * Real.sqrt ((R : ℝ) * p) := by linarith only [hu, h1]
  calc
    _ ≤ ((t : ℝ)+1) * ((t : ℝ)+1) * A := by exact_mod_cast hhi.le
    _ ≤ 2 * Real.sqrt ((R : ℝ) * p) * ((t : ℝ)+1) * A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' (by positivity))
        (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The dimension inequality with V=t+1 and M=pt yields a uniform
square-root error, with a constant depending only on p and d. -/
theorem parameters (p d : ℕ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R N : ℕ, 0 < R → N ≤ R*p →
      (∀ V M : ℕ, 0 < M → M ≤ R*p →
        M * (R + V + p * (2 * (M*d)) + 1) < R * (V * p) →
        N * M ≤ R + R*p*V + p * (R*d)) →
      (N:ℝ) ≤ (R:ℝ) + C * Real.sqrt ((R:ℝ) * p) := by
  let A := 4 + 2*p*p*d
  have ha : 0 < A := by unfold A; omega
  refine ⟨2 * (A : ℝ) * (p+d+2 : ℝ), by positivity, ?_⟩
  intro R N hr hN haux
  let t := Nat.sqrt (R / A)
  have hlo : t * t * A ≤ R := (Nat.le_div_iff_mul_le ha).mp (Nat.sqrt_le _)
  have hhi : R < (t+1) * (t+1) * A := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_sqrt _)
  have hp' : 0 < p := by omega
  have htR : t ≤ R := (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  have hNt : N * t ≤ R * t + R * (d+2) := by
    rcases Nat.eq_zero_or_pos t with ht | ht
    · simp [ht]
    have hM : p*t ≤ R*p := (Nat.mul_le_mul_left p htR).trans_eq (Nat.mul_comm _ _)
    have h := haux (t+1) (p*t) (Nat.mul_pos hp' ht) hM (dimension_room hp ht hlo)
    apply Nat.le_of_mul_le_mul_left _ hp'
    linarith only [h, Nat.le_mul_of_pos_right R hp']
  have hNt' : N * (t+1) ≤ R * (t+1) + R * (p+d+2) := by
    linarith only [hNt, hN, Nat.zero_le R]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (t : ℝ) + 1)
  calc
    _ ≤ (R : ℝ) * (t+1 : ℝ) + R * (p+d+2 : ℝ) := by exact_mod_cast hNt'
    _ ≤ (R : ℝ) * (t+1 : ℝ) +
        2 * A * Real.sqrt ((R : ℝ) * p) * (t+1 : ℝ) * (p+d+2 : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (sqrt_bound hp hr ha hlo hhi) (by positivity))
    _ = _ := by ring

end PrimeFactors.BW
