import PrimeFactors.Constants
import PrimeFactors.Iteration
import PrimeFactors.Completion

/-!
# Correlation decay from the complete sums of Lemma 3.3

Here p is the distinguished prime (called ℓ in the paper), W its local
factor, and P the list of other periodic factors. All constants in the
result depend only on the degree and the constant in the complete sums.
-/

noncomputable section
namespace PrimeFactors
open Finset Real

def shiftCount (B : ℝ) : ℕ := ⌊B ^ (0.1 : ℝ)⌋₊

def decayConstant (d : ℕ) (C : ℝ) : ℝ :=
  diffConstant (2 * (d * (d - 1)) + 3) * (5 * C + 3)

theorem decayConstant_ge_one {C : ℝ} (d : ℕ) (hC : 0 ≤ C) :
    1 ≤ decayConstant d C :=
  one_le_mul_of_one_le_of_one_le (diffConstant_ge_one _) (by linarith)

theorem iterDiff_periodic {W : ℤ → ℂ} {q : ℤ} (vs : List ℤ)
    (hw : Function.Periodic W q) : Function.Periodic (iterDiff vs W) q := by
  induction vs generalizing W with
  | nil => exact hw
  | cons v vs ih => exact ih (mulDiff_periodic hw v)

theorem iterDiff_bounded {W : ℤ → ℂ} (vs : List ℤ) (hw : ∀ t, ‖W t‖ ≤ 1) :
    ∀ t, ‖iterDiff vs W t‖ ≤ 1 := by
  induction vs generalizing W with
  | nil => exact hw
  | cons v vs ih => exact ih (mulDiff_bounded hw v)

theorem shiftCount_pos {B : ℝ} (hB : 1 ≤ B) : 1 ≤ shiftCount B :=
  Nat.floor_pos.mpr (one_le_rpow hB (by norm_num))

/-- Rounding the shift parameter costs at most a factor of two. -/
theorem shiftCount_lower {B : ℝ} (hB : 1 ≤ B) :
    B ^ (0.1 : ℝ) / 2 ≤ (shiftCount B : ℝ) := by
  have h1 : 1 ≤ (shiftCount B : ℝ) := by exact_mod_cast shiftCount_pos hB
  unfold shiftCount at *
  linarith [Nat.lt_floor_add_one (B ^ (0.1 : ℝ))]

private lemma reciprocal_shiftCount {B : ℝ} (hB : 1 ≤ B) :
    1 / (shiftCount B : ℝ) ≤ 2 * B ^ (-0.1 : ℝ) := by
  have hb := zero_lt_one.trans_le hB
  have hh : 0 < (shiftCount B : ℝ) := Nat.cast_pos.mpr (shiftCount_pos hB)
  rw [rpow_neg hb.le, ← div_eq_mul_inv, div_le_div_iff₀ hh (by positivity)]
  linarith [shiftCount_lower hB]

/-- The shifts satisfy Hq ≤ B for every auxiliary modulus q. -/
theorem shiftCount_mul_le {B : ℝ} {q : ℕ} (hB : 1 ≤ B)
    (hq : (q : ℝ) ≤ B ^ (0.52 : ℝ)) : (shiftCount B : ℝ) * q ≤ B := by
  have hb := zero_lt_one.trans_le hB
  have hh : (shiftCount B : ℝ) ≤ B ^ (0.1 : ℝ) := Nat.floor_le (by positivity)
  calc
    _ ≤ B ^ (0.1 : ℝ) * B ^ (0.52 : ℝ) :=
      mul_le_mul hh hq (Nat.cast_nonneg _) (by positivity)
    _ = B ^ ((0.1 : ℝ) + 0.52) := (rpow_add hb _ _).symm
    _ ≤ B ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hB (by norm_num)
    _ = _ := rpow_one _

private lemma iteration_rhs {B C : ℝ} {k d : ℕ} (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hk : k ≤ 2 * (d * (d - 1)) + 3) :
    diffConstant k * (1 / (shiftCount B : ℝ) + (5 * C + 1) * B ^ (-0.24 : ℝ)) ≤
      decayConstant d C * B ^ (-0.1 : ℝ) := by
  have hb := zero_lt_one.trans_le hB
  have hk' : diffConstant k ≤ diffConstant (2 * (d * (d - 1)) + 3) :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hk) 1)
  have he : B ^ (-0.24 : ℝ) ≤ B ^ (-0.1 : ℝ) :=
    rpow_le_rpow_of_exponent_le hB (by norm_num)
  rw [decayConstant, mul_assoc]
  refine mul_le_mul hk' ?_ (by positivity) (zero_le_one.trans (diffConstant_ge_one _))
  linarith only [reciprocal_shiftCount hB, mul_le_mul_of_nonneg_left he
    (show 0 ≤ 5 * C + 1 by linarith)]

/-- Take the 2^k-th root using monotonicity of powers. The constant D ≥ 1
may be kept unchanged, giving a common bound for every admissible k. -/
lemma undo_squares {B D x E : ℝ} {n : ℕ} (hB : 1 ≤ B) (hD : 1 ≤ D) (hn : 0 < n)
    (he : E * (n : ℝ) ≤ 0.1) (hx : (x / B) ^ n ≤ D * B ^ (-0.1 : ℝ)) :
    x ≤ D * B ^ (1 - E) := by
  have hb := zero_lt_one.trans_le hB
  have hd := zero_lt_one.trans_le hD
  have h : x / B ≤ D * B ^ (-E) := by
    refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) (hx.trans ?_)
    rw [mul_pow, ← rpow_mul_natCast hb.le]
    exact mul_le_mul (le_self_pow₀ hD hn.ne')
      (rpow_le_rpow_of_exponent_le hB (by linarith)) (by positivity) (by positivity)
  refine ((div_le_iff₀ hb).mp h).trans_eq ?_
  rw [sub_eq_add_neg, rpow_add hb, rpow_one]
  ring

private lemma decay_of_power {d k : ℕ} {B C x : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hk : k ≤ 2 * (d * (d - 1)) + 3)
    (hx : (x / B) ^ (2 ^ k : ℕ) ≤
      diffConstant k * (1 / (shiftCount B : ℝ) + (5 * C + 1) * B ^ (-0.24 : ℝ))) :
    x ≤ decayConstant d C * B ^ (1 - 16 * (scale d : ℝ) * delta d) := by
  refine undo_squares hB (decayConstant_ge_one d hC) (by positivity : 0 < (2 : ℕ) ^ k) ?_
    (hx.trans (iteration_rhs hB hC hk))
  have h := (le_div_iff₀ (show 0 < 10 * (2 : ℝ) ^ k by positivity)).mp
    (correlation_exponent d k hk)
  push_cast
  linarith

/-- Correlation decay for any product of the form supplied by the local
factorization of the correlation in Lemma 3.4. The only cancellation
hypothesis is the bound on *complete* sums of differences of W. -/
theorem correlation_decay {d p : ℕ} {L R : ℤ} {B C : ℝ}
    (P : List PeriodFactor) (W : ℤ → ℂ)
    (hB : 1 ≤ B) (hC : 0 ≤ C) (hJ : ((Icc L R).card : ℝ) ≤ 5 * B)
    (hk : P.length ≤ 2 * (d * (d - 1)) + 3)
    (hlo : B ^ (0.48 : ℝ) ≤ (p : ℝ)) (hhi : (p : ℝ) ≤ B ^ (0.52 : ℝ))
    (hf : ∀ e ∈ P, (e.1 : ℝ) ≤ B ^ (0.52 : ℝ) ∧
      (∀ t, ‖e.2 t‖ ≤ 1) ∧ Function.Periodic e.2 (e.1 : ℤ))
    (hw : ∀ t, ‖W t‖ ≤ 1) (hper : Function.Periodic W (p : ℤ))
    (hfull : ∀ vs, ValidShifts (shiftCount B) (P.map Prod.fst) vs →
      ‖∑ i ∈ range p, iterDiff vs W (i : ℤ)‖ ≤ C * sqrt p) :
    ‖∑ t ∈ Icc L R, withFactors P W t‖ ≤
      decayConstant d C * B ^ (1 - 16 * (scale d : ℝ) * delta d) := by
  have hb := zero_lt_one.trans_le hB
  have hp : 0 < p := Nat.cast_pos.mp ((rpow_pos_of_pos hb _).trans_le hlo)
  have hvalid : ValidFactors B (shiftCount B) P :=
    fun e he => ⟨shiftCount_mul_le hB (hf e he).1, (hf e he).2⟩
  refine decay_of_power hB hC hk ?_
  refine iterated_differencing P W hb (shiftCount_pos hB) hJ (by positivity)
    hvalid hw ?_
  intro vs hvs l r hsub
  exact normalized_completion hp hC hB hlo hhi
    ((Nat.cast_le.mpr (card_le_card hsub)).trans hJ)
    (iterDiff_bounded vs hw) (iterDiff_periodic vs hper) (hfull vs hvs)

/-- The interval I = [-2B, 2B] ∩ ℤ used in Lemma 3.4. -/
def correlationInterval (B : ℝ) : Finset ℤ := Icc (-⌊2 * B⌋) ⌊2 * B⌋

theorem correlationInterval_card {B : ℝ} (hB : 1 ≤ B) :
    ((correlationInterval B).card : ℝ) ≤ 5 * B := by
  have hnonneg : 0 ≤ ⌊2 * B⌋ := Int.floor_nonneg.mpr (by linarith)
  have hcount := congrArg (fun z : ℤ => (z : ℝ))
    (Int.card_Icc_of_le (-⌊2 * B⌋) ⌊2 * B⌋ (by omega))
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_one, Int.cast_sub, Int.cast_neg] at hcount
  unfold correlationInterval
  linarith [Int.floor_le (2 * B)]

/-- A common coefficient of √p for the bounds in Lemma 3.3. -/
def completeCoeff (d : ℕ) : ℝ := 1 + 3 * d * (2 : ℝ) ^ (2 * (d * (d - 1)) + 3)

theorem completeCoeff_nonneg (d : ℕ) : 0 ≤ completeCoeff d := by
  unfold completeCoeff
  positivity

private lemma absorb_complete_bound {d p k : ℕ} (hp : 1 ≤ (p : ℝ))
    (hk : k ≤ 2 * (d * (d - 1)) + 3) :
    (2 * ((d : ℝ) - 1) * 2 ^ k - 2) * sqrt p + 1 + d * (2 : ℝ) ^ k ≤
      completeCoeff d * sqrt p := by
  have hp' := one_le_sqrt.mpr hp
  have hcoeff : 2 * ((d : ℝ) - 1) * 2 ^ k - 2 ≤ 2 * d * (2 : ℝ) ^ k := by
    linarith [show 0 ≤ (2 : ℝ) ^ k by positivity]
  have hsmall : 1 + d * (2 : ℝ) ^ k ≤ (1 + d * (2 : ℝ) ^ k) * sqrt p :=
    le_mul_of_one_le_right (by positivity) hp'
  rw [add_assoc]
  refine (add_le_add (mul_le_mul_of_nonneg_right hcoeff (sqrt_nonneg _)) hsmall).trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
  calc
    _ = 1 + 3 * d * (2 : ℝ) ^ k := by ring
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (by positivity))

/-- The precise numerical input of Lemma 3.3 implies the bound in
Lemma 3.4 once the periodic factorization has been supplied. -/
theorem correlation_of_complete_bound {d p : ℕ} {B : ℝ}
    (P : List PeriodFactor) (W : ℤ → ℂ)
    (hB : 1 ≤ B) (hk : P.length ≤ 2 * (d * (d - 1)) + 3)
    (hlo : B ^ (0.48 : ℝ) ≤ (p : ℝ)) (hhi : (p : ℝ) ≤ B ^ (0.52 : ℝ))
    (hf : ∀ e ∈ P, (e.1 : ℝ) ≤ B ^ (0.52 : ℝ) ∧
      (∀ t, ‖e.2 t‖ ≤ 1) ∧ Function.Periodic e.2 (e.1 : ℤ))
    (hw : ∀ t, ‖W t‖ ≤ 1) (hper : Function.Periodic W (p : ℤ))
    (hfull : ∀ vs, ValidShifts (shiftCount B) (P.map Prod.fst) vs →
      ‖∑ i ∈ range p, iterDiff vs W (i : ℤ)‖ ≤
        (2 * ((d : ℝ) - 1) * 2 ^ P.length - 2) * sqrt p + 1 + d * (2 : ℝ) ^ P.length) :
    ‖∑ t ∈ correlationInterval B, withFactors P W t‖ ≤
      decayConstant d (completeCoeff d) * B ^ (1 - 16 * (scale d : ℝ) * delta d) := by
  have hp := (one_le_rpow hB (show (0 : ℝ) ≤ 0.48 by norm_num)).trans hlo
  exact correlation_decay P W hB (completeCoeff_nonneg d) (correlationInterval_card hB)
    hk hlo hhi hf hw hper (fun vs hvs => (hfull vs hvs).trans (absorb_complete_bound hp hk))

end PrimeFactors
end
