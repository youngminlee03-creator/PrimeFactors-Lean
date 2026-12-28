import PrimeFactors.Kernel

/-! A finite discrepancy inequality obtained by smoothing an interval indicator
from above and below on a uniform grid. -/

noncomputable section
namespace PrimeFactors
open Finset

theorem smoothing_bound {ι : Type*} {s : Finset ι} {z : ι → ℝ} {M k : ℕ} {E η T : ℝ}
    (hm : 0 < M) (he : 0 ≤ E) (hη : 0 < η) (hT : 0 ≤ T)
    (hz : ∀ i ∈ s, 0 ≤ z i ∧ z i < 1)
    (hfull : ∀ x : ℝ, ∑ j ∈ range M, bump k (x - grid M j) = gridMass M k)
    (hgrid : ∀ y : ℝ,
      |(∑ i ∈ s, bump k (z i - y)) - (s.card : ℝ) * gridMass M k / M| ≤ E)
    (htail : ∀ x : ℝ, η ≤ |x| → |x| ≤ 1-η → bump k x ≤ T)
    (hsets : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < 1 →
      ∃ U L : Finset ℕ, U ⊆ range M ∧ L ⊆ range M ∧
        (U.card : ℝ) ≤ M * (b - a + 4 * η) + 4 ∧
        M * (b - a - 2 * η) - 2 ≤ (L.card : ℝ) ∧
        (∀ x : ℝ, 0 ≤ x → x < 1 → a < x ∧ x ≤ b → ∀ j ∈ range M, j ∉ U →
          η ≤ |x - grid M j| ∧ |x - grid M j| ≤ 1 - η) ∧
        (∀ x : ℝ, 0 ≤ x → x < 1 → ¬ (a < x ∧ x ≤ b) → ∀ j ∈ L,
          η ≤ |x - grid M j| ∧ |x - grid M j| ≤ 1 - η)) :
    FixedIntervals s z ((s.card : ℝ) * (4*η + 4/M + M*T) + M*E) := by
  intro a b ha hab hb
  obtain ⟨U, L, hu, hl, huc, hlc, hout, hin⟩ := hsets a b ha hab hb
  have hm' : 0 < (M : ℝ) := Nat.cast_pos.mpr hm
  have hnon (x : ℝ) : 0 ≤ bump k x := pow_nonneg (sq_nonneg _) k
  have hmass : 1 ≤ gridMass M k := by
    have h := single_le_sum (f := fun j => bump k (0 - grid M j))
      (fun _ _ => hnon _) (mem_range.mpr hm)
    simpa only [gridMass, grid, bump, Nat.cast_zero, zero_div, sub_zero, mul_zero, Real.cos_zero,
      one_pow] using h
  have hg := zero_lt_one.trans_le hmass
  have hsize (t : Finset ℕ) (ht : t ⊆ range M) : (t.card : ℝ) ≤ M :=
    Nat.cast_le.mpr ((card_le_card ht).trans_eq (card_range M))
  let A (t : Finset ℕ) (i : ι) := ∑ j ∈ t, bump k (z i - grid M j)
  let c := (s.card : ℝ) * gridMass M k / M
  have hc : 0 ≤ c := by unfold c; positivity
  -- Any part of the grid has total error bounded by M times the error at one point.
  have hpart (t : Finset ℕ) (ht : t ⊆ range M) :
      |(∑ i ∈ s, A t i) - t.card * c| ≤ M * E := by
    unfold A
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (sum_le_card_nsmul _ _ E (fun j _ => hgrid (grid M j)))
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hsize t ht) he
  have hfar (t : Finset ℕ) (ht : t ⊆ range M) (i : ι)
      (h : ∀ j ∈ t, η ≤ |z i - grid M j| ∧ |z i - grid M j| ≤ 1 - η) :
      A t i ≤ M * T := by
    apply le_trans (sum_le_card_nsmul t _ T (fun j hj => htail _ (h j hj).1 (h j hj).2))
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hsize t ht) hT
  -- For a point inside the interval, the omitted grid mass is small.
  have hupper (i : ι) (hi : i ∈ s) :
      (if a < z i ∧ z i ≤ b then (1 : ℝ) else 0) * gridMass M k ≤ A U i + M * T := by
    split
    · next h =>
      have hf := hfar (range M \ U) sdiff_subset i fun j hj =>
        hout (z i) (hz i hi).1 (hz i hi).2 h j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2
      unfold A at hf ⊢
      rw [sum_sdiff_eq_sub hu, hfull] at hf
      linarith only [hf]
    · rw [zero_mul]
      exact add_nonneg (sum_nonneg (fun _ _ => hnon _)) (by positivity)
  -- For a point outside the interval, the mass on the inner grid is small.
  have hlower (i : ι) (hi : i ∈ s) :
      A L i ≤ (if a < z i ∧ z i ≤ b then (1 : ℝ) else 0) * gridMass M k + M * T := by
    split
    · rw [one_mul]
      apply le_add_of_le_of_nonneg _ (by positivity)
      rw [← hfull (z i)]
      exact sum_le_sum_of_subset_of_nonneg hl (fun _ _ _ => hnon _)
    · next h =>
      rw [zero_mul, zero_add]
      exact hfar L hl i (hin (z i) (hz i hi).1 (hz i hi).2 h)
  have hu' := sum_le_sum hupper
  have hl' := sum_le_sum hlower
  simp only [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, sum_boole] at hu' hl'
  -- Convert grid cardinalities to masses and divide out the full grid mass.
  have hub : U.card * c ≤ s.card * gridMass M k * (b - a + 4*η + 4/M) := by
    refine (mul_le_mul_of_nonneg_right huc hc).trans_eq ?_
    unfold c
    field_simp
  have hlb : s.card * gridMass M k * (b - a - 4*η - 4/M) ≤ L.card * c := by
    have h : M * (b - a - 4*η) - 4 ≤ (L.card : ℝ) := by
      linarith only [hlc, mul_nonneg hm'.le hη.le]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h hc)
    unfold c
    field_simp
  have herr := le_mul_of_one_le_right
    (show 0 ≤ (s.card : ℝ) * (M * T) + M * E by positivity) hmass
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_right _ hg
    linarith only [hl', hlb, herr, (abs_le.mp (hpart L hl)).1]
  · apply le_of_mul_le_mul_right _ hg
    linarith only [hu', hub, herr, (abs_le.mp (hpart U hu)).2]

end PrimeFactors
end
