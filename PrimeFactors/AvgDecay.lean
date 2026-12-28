import PrimeFactors.AvgIteration

/-!
# Decay from averaged complete sums

The number of shifts is chosen just below the distinguished period.
The cost of averaging over all nonzero residues is absorbed by the
quarter-power saving in the complete sums.
-/

noncomputable section
namespace PrimeFactors
open Real Finset

def avgConstant (d : ℕ) : ℝ :=
  diffConstant (2 * (d * (d - 1)) + 3) * (3 + 5 * (2 : ℝ) ^ (2 * (d * (d - 1)) + 3))

theorem avgConstant_ge_one (d : ℕ) : 1 ≤ avgConstant d := by
  apply one_le_mul_of_one_le_of_one_le (diffConstant_ge_one _)
  linarith [show 0 ≤ (2 : ℝ) ^ (2 * (d * (d - 1)) + 3) by positivity]

theorem avgConstant_nonneg (d : ℕ) : 0 ≤ avgConstant d :=
  zero_le_one.trans (avgConstant_ge_one d)

/-- The loss at k stages is at most 3kδ in the exponent of B. -/
private lemma avg_exponents (d k : ℕ) (hd : 2 ≤ d) (hk : k ≤ 2 * (d * (d-1)) + 3) :
    delta d ≤ 0.01 ∧ 3 * delta d * k + -((0.5 - delta d) * 0.25) ≤ -0.1 := by
  have hk' : (k : ℝ) ≤ 2 * (scale d : ℝ) := by
    have hkw : k ≤ 2 * width d := by unfold width; omega
    have hkw' : (k : ℝ) ≤ 2 * (width d : ℝ) := by exact_mod_cast hkw
    linarith [width_scale hd, Nat.cast_nonneg (α := ℝ) d]
  have hh : 1 ≤ (scale d : ℝ) := by exact_mod_cast scale_pos d
  have he := correlation_exponent d 1 (by omega)
  have hsmall := le_mul_of_one_le_left (delta_pos d).le hh
  have hcost := mul_le_mul_of_nonneg_right hk' (delta_pos d).le
  constructor <;> linarith only [he, hsmall, hcost]

private lemma avg_mass_bound {d k p H : ℕ} {W : ℤ → ℂ} {B : ℝ}
    (hd : 2 ≤ d) (hB : 1 ≤ B) (hp : 0 < p) (hH : 0 < (H : ℝ))
    (hk : k ≤ 2 * (d * (d - 1)) + 3)
    (hlo : B ^ (0.5 - delta d) ≤ (p : ℝ)) (hhi : (p : ℝ) ≤ B ^ (0.5 + delta d))
    (hfloor : B ^ (0.5 - 2 * delta d) / 2 ≤ (H : ℝ)) (hlight : lightWave d p W) :
    shiftMass p k W / ((p : ℝ) * H ^ k) ≤ (2 : ℝ) ^ k * B ^ (-0.1 : ℝ) := by
  have hb := zero_lt_one.trans_le hB
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hratio : (p : ℝ) / H ≤ 2 * B ^ (3 * delta d) := by
    refine (div_le_div₀ (by positivity) hhi (by positivity) hfloor).trans_eq ?_
    rw [show 3 * delta d = (0.5 + delta d) - (0.5 - 2 * delta d) by ring,
      rpow_sub hb (0.5 + delta d) (0.5 - 2 * delta d)]
    field_simp
  have hquarter : (p : ℝ) ^ (0.75 : ℝ) / p ≤ B ^ (-((0.5 - delta d) * 0.25)) := by
    rw [← rpow_sub_one hp'.ne', show (0.75 : ℝ) - 1 = -0.25 by norm_num,
      rpow_neg hp'.le, rpow_neg hb.le, rpow_mul hb.le]
    exact inv_anti₀ (by positivity) (rpow_le_rpow (by positivity) hlo (by norm_num))
  calc
    _ ≤ ((p : ℝ) ^ k * (p : ℝ) ^ (0.75 : ℝ)) / ((p : ℝ) * H ^ k) :=
      div_le_div_of_nonneg_right (hlight k hk) (by positivity)
    _ = ((p : ℝ) / H) ^ k * ((p : ℝ) ^ (0.75 : ℝ) / p) := by
      rw [div_pow]
      field_simp
    _ ≤ (2 * B ^ (3 * delta d)) ^ k * B ^ (-((0.5 - delta d) * 0.25)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hratio _) hquarter
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_pow, ← rpow_mul_natCast hb.le, mul_assoc, ← rpow_add hb]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hB (avg_exponents d k hd hk).2) (by positivity)

private lemma avg_rhs {d k p H : ℕ} {W : ℤ → ℂ} {B : ℝ}
    (hd : 2 ≤ d) (hB : 1 ≤ B) (hp : 0 < p) (hH : 0 < (H : ℝ))
    (hk : k ≤ 2 * (d * (d - 1)) + 3)
    (hlo : B ^ (0.5 - delta d) ≤ (p : ℝ)) (hhi : (p : ℝ) ≤ B ^ (0.5 + delta d))
    (hfloor : B ^ (0.5 - 2 * delta d) / 2 ≤ (H : ℝ)) (hlight : lightWave d p W) :
    diffConstant k * (1 / (H : ℝ) + ((p : ℝ) / B +
      5 * shiftMass p k W / ((p : ℝ) * H ^ k))) ≤ avgConstant d * B ^ (-0.1 : ℝ) := by
  have hb := zero_lt_one.trans_le hB
  have hδ := (avg_exponents d k hd hk).1
  have hrecip : 1 / (H : ℝ) ≤ 2 * B ^ (-0.1 : ℝ) := by
    have hle := (rpow_le_rpow_of_exponent_le hB
      (show (0.1 : ℝ) ≤ 0.5 - 2 * delta d by linarith)).trans (div_le_iff₀ (by norm_num) |>.mp hfloor)
    rw [rpow_neg hb.le, ← div_eq_mul_inv, div_le_div_iff₀ hH (by positivity)]
    linarith
  have hrem : (p : ℝ) / B ≤ B ^ (-0.1 : ℝ) := by
    rw [div_le_iff₀ hb, ← rpow_add_one hb.ne']
    exact hhi.trans (rpow_le_rpow_of_exponent_le hB (by linarith))
  have hmass := avg_mass_bound hd hB hp hH hk hlo hhi hfloor hlight
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
    (by positivity : 0 ≤ B ^ (-0.1 : ℝ))
  have hdc : diffConstant k ≤ diffConstant (2 * (d * (d - 1)) + 3) :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hk) 1)
  have hnonneg := shiftMass_nonneg p k W
  rw [avgConstant, mul_assoc, mul_div_assoc]
  refine mul_le_mul hdc ?_ (by positivity) (zero_le_one.trans (diffConstant_ge_one _))
  linarith only [hrecip, hrem, hmass, h2]

/-- Correlation bound from average cancellation in the full-period
multiplicative differences. The exponent agrees with Lemma 3.4. -/
theorem avg_correlation {d p : ℕ} {B : ℝ} (P : List PeriodFactor) (W : ℤ → ℂ)
    (hd : 2 ≤ d) (hp : p.Prime) (hB : 1 < B)
    (hk : P.length ≤ 2 * (d * (d-1)) + 3)
    (hlo : B ^ (0.5 - delta d) ≤ (p : ℝ)) (hhi : (p : ℝ) ≤ B ^ (0.5 + delta d))
    (hf : ∀ e ∈ P, (e.1 : ℝ) ≤ B ^ (0.5 + delta d) ∧ Nat.Coprime e.1 p ∧
      (∀ t, ‖e.2 t‖ ≤ 1) ∧ Function.Periodic e.2 (e.1 : ℤ))
    (hw : ∀ t, ‖W t‖ ≤ 1) (hper : Function.Periodic W (p : ℤ))
    (hlight : lightWave d p W) :
    ‖∑ t ∈ correlationInterval B, withFactors P W t‖ ≤
      avgConstant d * B ^ (1 - 16 * (scale d : ℝ) * delta d) := by
  have hb := zero_lt_one.trans hB
  let H := ⌊B ^ (0.5 - 2 * delta d)⌋₊
  have hδ := delta_pos d
  have hsmall := (avg_exponents d P.length hd hk).1
  have hH : 1 ≤ H := Nat.floor_pos.mpr (one_le_rpow hB.le (by linarith))
  have hH' : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have hfloor : B ^ (0.5 - 2 * delta d) / 2 ≤ (H : ℝ) := by
    unfold H at *
    linarith [Nat.lt_floor_add_one (B ^ (0.5 - 2 * delta d))]
  have hupper : (H : ℝ) ≤ B ^ (0.5 - 2 * delta d) := Nat.floor_le (by positivity)
  have hHp : H < p := Nat.cast_lt (α := ℝ) |>.mp
    (hupper.trans_lt ((rpow_lt_rpow_of_exponent_lt hB (by linarith : 0.5 - 2 * delta d <
      0.5 - delta d)).trans_le hlo))
  have hvalid : ValidFactors B H P := by
    intro e he
    obtain ⟨hq, _, hq', hqper⟩ := hf e he
    refine ⟨?_, hq', hqper⟩
    calc
      _ ≤ B ^ (0.5 - 2 * delta d) * B ^ (0.5 + delta d) :=
        mul_le_mul hupper hq (by positivity) (by positivity)
      _ = B ^ (0.5 - 2 * delta d + (0.5 + delta d)) := (rpow_add hb _ _).symm
      _ ≤ B ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hB.le (by linarith)
      _ = _ := rpow_one _
  have hpow := avg_iterated P W hb hH hHp (correlationInterval_card hB.le) hvalid
    (fun e he => (hf e he).2.1) hw hper
  refine undo_squares hB.le (avgConstant_ge_one d)
    (by positivity : 0 < (2 : ℕ) ^ P.length) ?_
    (hpow.trans (avg_rhs hd hB.le hp.pos (zero_lt_one.trans_le hH') hk hlo hhi hfloor hlight))
  have he := (le_div_iff₀ (show 0 < 10 * (2 : ℝ) ^ P.length by positivity)).mp
    (correlation_exponent d P.length hk)
  push_cast
  linarith

end PrimeFactors
