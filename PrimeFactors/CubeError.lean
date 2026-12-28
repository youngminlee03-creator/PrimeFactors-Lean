import PrimeFactors.IdealLog

/-! Bounding the change in volume from enlarging or shrinking a cube
in each coordinate. The inner side length uses natural subtraction. -/

noncomputable section
namespace PrimeFactors
open Real

theorem cube_error {d : ℕ} (hd : 0 < d) {B C : ℝ} (hB : 1 ≤ B) (hC : 1 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ T U u n : ℕ, 1 ≤ T → 0 < n → (n : ℝ) ≤ C * T ^ d →
      (U : ℝ) ≤ B * (n : ℝ) ^ ((1 : ℝ) / d) →
      (T - 2 * U) ^ d ≤ u * n → u * n ≤ (T + 2 * U) ^ d →
      |(u : ℝ) / T ^ d - 1 / (n : ℝ)| ≤ D / T * (n : ℝ) ^ ((1 : ℝ) / d - 1) := by
  let Z := 1 + 2 * B * C ^ ((1 : ℝ) / d)
  have hb := zero_lt_one.trans_le hB
  have hc := zero_lt_one.trans_le hC
  have hz : 0 < Z := by unfold Z; positivity
  let D := 1 + 2 * B * d * Z ^ (d - 1)
  refine ⟨D, le_add_of_nonneg_right (by positivity), ?_⟩
  intro T U u n hT hn hnT hU hlo hhi
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdr : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let R := (n : ℝ) ^ ((1 : ℝ) / d)
  have hr : 0 < R := by unfold R; positivity
  have hrT : R ≤ C ^ ((1 : ℝ) / d) * T := by
    refine (Real.rpow_le_rpow hnr.le hnT (by positivity : 0 ≤ (1 : ℝ) / d)).trans_eq ?_
    rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_natCast_mul ht.le,
      mul_one_div_cancel hdr.ne', Real.rpow_one]
  change (U : ℝ) ≤ B * R at hU
  have hbound : (T : ℝ) + 2 * U ≤ Z * T := by
    unfold Z
    linarith only [hU, mul_le_mul_of_nonneg_left hrT hb.le]
  have hside (m : ℕ) (hm : T - 2 * U ≤ m) (hm' : m ≤ T + 2 * U) :
      |(m : ℝ)^d - (T : ℝ)^d| ≤ D * R * (T : ℝ)^(d-1) := by
    have ha : (T : ℝ) ≤ m + 2 * (U : ℝ) := by
      exact_mod_cast (show T ≤ m + 2 * U by omega)
    have ha' : (m : ℝ) ≤ T + 2 * (U : ℝ) := by exact_mod_cast hm'
    have habs : |(m : ℝ) - T| ≤ 2 * B * R := by
      rw [abs_le]
      constructor <;> linarith
    have hmax : max |(m : ℝ)| |(T : ℝ)| ≤ Z * T := by
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos ht]
      exact (max_le ha' (le_add_of_nonneg_right (by positivity))).trans hbound
    refine (abs_pow_sub_pow_le (m : ℝ) T d).trans ?_
    calc
      _ ≤ 2 * B * R * d * (Z * T)^(d-1) := by gcongr
      _ = (2 * B * d * Z^(d-1)) * R * (T : ℝ)^(d-1) := by rw [mul_pow]; ring
      _ ≤ _ := by
        have hD : 2 * B * d * Z^(d-1) ≤ D := le_add_of_nonneg_left zero_le_one
        gcongr
  have he : |(u : ℝ) * n - (T : ℝ)^d| ≤ D * R * (T : ℝ)^(d-1) := by
    rw [abs_le]
    have hl : ((T - 2 * U : ℕ) : ℝ)^d ≤ (u : ℝ) * n := by exact_mod_cast hlo
    have hh : (u : ℝ) * n ≤ ((T + 2 * U : ℕ) : ℝ)^d := by exact_mod_cast hhi
    have hl' := (abs_le.mp (hside (T - 2 * U) le_rfl (by omega))).1
    have hh' := (abs_le.mp (hside (T + 2 * U) (by omega) le_rfl)).2
    constructor <;> linarith only [hl, hh, hl', hh']
  rw [Real.rpow_sub_one hnr.ne', div_sub_div _ _ (pow_pos ht d).ne' hnr.ne', mul_one,
    abs_div, abs_of_pos (mul_pos (pow_pos ht d) hnr)]
  refine (div_le_div_of_nonneg_right he (by positivity)).trans_eq ?_
  change D * R * (T : ℝ)^(d-1) / ((T : ℝ)^d * n) = D / T * (R / n)
  rw [show (T : ℝ)^d = (T : ℝ)^(d-1) * T by rw [← pow_succ, Nat.sub_add_cancel hd]]
  field_simp

end PrimeFactors
