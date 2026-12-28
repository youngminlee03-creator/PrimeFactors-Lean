import PrimeFactors.Constants
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The summation and error absorption in §4, after dividing counts by X.
The estimates for individual rectangles must be supplied independently. -/
noncomputable section
namespace PrimeFactors
open Finset Filter Topology Real

/-- Sum the per-rectangle discrepancy bounds. Here c i is the count in
rectangle i divided by X and w i the corresponding sum of ρ(pQ)/(pQ).
The same A can be chosen large enough for both estimates. -/
theorem sum_rectangles {ι : Type*} (s : Finset ι) (c w : ι → ℝ)
    {A X δ : ℝ} (hA : 0 ≤ A) (hx : 1 < X)
    (hcard : (s.card : ℝ) ≤ A * log X ^ 4)
    (h : ∀ i ∈ s, |c i - w i| ≤ A * w i / log X + A * (log X / X ^ (6 * δ))) :
    |(∑ i ∈ s, c i) - ∑ i ∈ s, w i| ≤
      A * (∑ i ∈ s, w i) / log X + A ^ 2 * (log X ^ 5 / X ^ (6 * δ)) := by
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ s).trans ((sum_le_sum h).trans ?_)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- Normalized discrepancy estimate after summing rectangles. -/
def Discrepancy (δ : ℝ) (N W : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop,
    |N X - W X| ≤ A * W X / log X + A ^ 2 * (log X ^ 5 / X ^ (6 * δ))

theorem limit_of_discrepancy {δ L : ℝ} {N W : ℝ → ℝ} (hδ : 0 < δ)
    (h : Discrepancy δ N W) (hW : Tendsto W atTop (𝓝 L)) : Tendsto N atTop (𝓝 L) := by
  obtain ⟨A, _, hA⟩ := h
  have h₁ := (hW.const_mul A).div_atTop tendsto_log_atTop
  have h₂ : Tendsto (fun X : ℝ => log X ^ 5 / X ^ (6 * δ)) atTop (𝓝 0) := by
    simpa only [rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((5 : ℕ) : ℝ)
        (show 0 < 6 * δ by positivity)).tendsto_div_nhds_zero
  have hb := h₁.add (h₂.const_mul (A ^ 2))
  rw [mul_zero, add_zero] at hb
  have herr : Tendsto (fun X => N X - W X) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hA hb
  simpa using herr.add hW

/-- Exponent conversion in the Erdős–Turán step. Here Y and B are
the lower endpoints from §2, with p starting at B^d. -/
theorem fourier_saving {d : ℕ} {B X Y : ℝ} (hx : 1 < X)
    (hB : X ^ (2 * ((1 + delta d) / (scale d : ℝ))) ≤ B)
    (hsize : B ^ d * Y ≤ X ^ (1 + 2 * delta d)) :
    B ^ d * Y / B ^ (4 * (scale d : ℝ) * delta d) ≤ X ^ (1 - 6 * delta d) := by
  have hx0 := zero_lt_one.trans hx
  have hb := (rpow_pos_of_pos hx0 _).trans_le hB
  have hs := scale_pos_cast d
  have hδ := delta_pos d
  have hpow : X ^ (8 * delta d) ≤ B ^ (4 * (scale d : ℝ) * delta d) := by
    refine le_trans ?_ (rpow_le_rpow (rpow_pos_of_pos hx0 _).le hB (by positivity))
    rw [← rpow_mul hx0.le]
    apply rpow_le_rpow_of_exponent_le hx.le
    field_simp
    nlinarith
  calc
    _ ≤ X ^ (1 + 2 * delta d) / B ^ (4 * (scale d : ℝ) * delta d) :=
      div_le_div_of_nonneg_right hsize (by positivity)
    _ ≤ X ^ (1 + 2 * delta d) / X ^ (8 * delta d) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    _ = _ := by rw [← rpow_sub hx0]; congr 1; ring

end PrimeFactors
