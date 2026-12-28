import PrimeFactors.Scales

/-! Lower bounds on p and Q in terms of the scale B of an occupied box. -/

noncomputable section
namespace PrimeFactors
open Real Finset

/-- The first coordinate is at least B^d. The second is at least
B^((width d − 2)/2), which is B raised to the power d(d−1)/2. -/
theorem sample_floor {F : Polynomial ℤ} {d : ℕ} {X : ℝ} {b : ℕ × ℕ} {i : Sample}
    (hd : 2 ≤ d) (hx : 1 < X) (hl : 3 ≤ log X)
    (hi : i ∈ block (samples F d X) X b) :
    boxB d X b ^ d ≤ pCoord i ∧ boxB d X b ^ (((width d : ℝ) - 2) / 2) ≤ qCoord i := by
  obtain ⟨hmem, rfl⟩ := mem_filter.mp hi
  have ht := mem_sample_tuple hmem
  have hp := (tuple_bounds hd hx ht).1.1
  obtain ⟨⟨_, hp₁, hp₂⟩, hq, hcard⟩ := mem_tuples.mp ht
  have hx0 := zero_lt_one.trans hx
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : max (binRatio X ^ (cell X i).1) (X ^ (2 * d * lowerExp d)) ≤ pCoord i :=
    max_le (bucket_mem hl hp).1 hp₁
  have hm0 : 0 ≤ max (binRatio X ^ (cell X i).1) (X ^ (2 * d * lowerExp d)) :=
    le_trans (rpow_pos_of_pos hx0 _).le (le_max_right _ _)
  constructor
  · rw [boxB, rpow_inv_natCast_pow hm0 (by omega)]
    exact hm
  have hB : boxB d X (cell X i) ≤ X ^ (2 * upperExp d) := by
    refine (rpow_le_rpow hm0 (hm.trans hp₂.le) (inv_nonneg.mpr hd0.le)).trans_eq ?_
    rw [← rpow_mul hx0.le]
    congr 1
    field_simp
  have hw : 2 ≤ (width d : ℝ) := by
    exact_mod_cast (show 2 ≤ width d by unfold width; omega)
  have hδ := delta_pos d
  have hwδ : (width d : ℝ) * delta d ≤ 1 := by
    have hwle : (width d : ℝ) ≤ (scale d : ℝ) := by linarith [width_scale hd]
    have hs := (saving_bounds d).2
    unfold saving at hs
    linarith only [hs, mul_le_mul_of_nonneg_right hwle hδ.le]
  have hexp : 2 * upperExp d * (((width d : ℝ) - 2) / 2) ≤ width d * lowerExp d := by
    have hs := scale_pos_cast d
    unfold upperExp lowerExp
    field_simp
    linarith only [hwδ, hδ]
  calc
    _ ≤ (X ^ (2 * upperExp d)) ^ (((width d : ℝ) - 2) / 2) :=
      rpow_le_rpow (zero_le_one.trans (boxB_ge_one hd hx _)) hB (by linarith only [hw])
    _ ≤ X ^ ((width d : ℝ) * lowerExp d) := by
      rw [← rpow_mul hx0.le]
      exact rpow_le_rpow_of_exponent_le hx.le hexp
    _ ≤ qCoord i := by
      rw [mul_comm, rpow_mul_natCast hx0.le, ← hcard, ← prod_const, qCoord, Nat.cast_prod]
      exact prod_le_prod (fun _ _ => by positivity) (fun p h => (hq p h).2.1)

end PrimeFactors
