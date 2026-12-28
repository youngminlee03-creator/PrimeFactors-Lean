import PrimeFactors.Rectangles

/-! §4. Transfer from a discrepancy bound for fixed intervals to a
moving interval (X/(pQ), 2X/(pQ)]. This is a finite lemma. -/

noncomputable section
namespace PrimeFactors
open Finset Real

variable {ι : Type*}

/-- The fixed-interval estimate that is needed from Erdős–Turán and Lemma 2.2.
The sample points z are indexed so that multiplicities are preserved. -/
def FixedIntervals (s : Finset ι) (z : ι → ℝ) (D : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < 1 →
    |(((s.filter fun i => a < z i ∧ z i ≤ b).card : ℝ)) - s.card * (b - a)| ≤ D

theorem moving_interval_bound (s : Finset ι) (z x : ι → ℝ) {u v D : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hshort : v ≤ 2*u) (hv : 2*v < 1)
    (hx : ∀ i ∈ s, u ≤ x i ∧ x i ≤ v) (hd : FixedIntervals s z D) :
    |((s.filter fun i => x i < z i ∧ z i ≤ 2*x i).card : ℝ) - ∑ i ∈ s, x i| ≤
      D + 2 * (s.card : ℝ) * (v - u) := by
  have hin : (s.filter fun i => v < z i ∧ z i ≤ 2*u) ⊆
      (s.filter fun i => x i < z i ∧ z i ≤ 2*x i) := by
    intro i hi
    obtain ⟨his, hlo, hhi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨his, (hx i his).2.trans_lt hlo, hhi.trans
      (mul_le_mul_of_nonneg_left (hx i his).1 (by norm_num))⟩
  have hout : (s.filter fun i => x i < z i ∧ z i ≤ 2*x i) ⊆
      (s.filter fun i => u < z i ∧ z i ≤ 2*v) := by
    intro i hi
    obtain ⟨his, hlo, hhi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨his, (hx i his).1.trans_lt hlo, hhi.trans
      (mul_le_mul_of_nonneg_left (hx i his).2 (by norm_num))⟩
  have hmin : (s.card : ℝ) * u ≤ ∑ i ∈ s, x i := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => (hx i hi).1
  have hmax : ∑ i ∈ s, x i ≤ (s.card : ℝ) * v := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => (hx i hi).2
  have h₁ := (abs_le.mp (hd v (2*u) (hu.trans huv) hshort (by linarith))).1
  have h₂ := (abs_le.mp (hd u (2*v) hu (by linarith) hv)).2
  apply abs_le.mpr
  constructor
  · linarith only [h₁, hmax, Nat.cast_le (α := ℝ) |>.mpr (card_le_card hin)]
  · linarith only [h₂, hmin, Nat.cast_le (α := ℝ) |>.mpr (card_le_card hout)]

/-- Use x i = X / (pQ) with U ≤ pQ ≤ (1+1/log X)^2 U.
This is the relative error needed before summing the rectangles. -/
theorem rectangle_interval_bound (s : Finset ι) (z modulus : ι → ℝ) {X U D : ℝ}
    (hx : 1 < X) (hl : 3 ≤ log X) (hu : 2*X < U)
    (hm : ∀ i ∈ s, U ≤ modulus i ∧ modulus i ≤ (1 + 1/log X)^2 * U)
    (hd : FixedIntervals s z D) :
    |((s.filter fun i => X / modulus i < z i ∧ z i ≤ 2 * (X / modulus i)).card : ℝ)
      - ∑ i ∈ s, X / modulus i| ≤ D + 6 * (∑ i ∈ s, X / modulus i) / log X := by
  have hx0 := zero_lt_one.trans hx
  have hu0 : 0 < U := by linarith
  have hl0 : 0 < log X := by linarith
  let r := (1 + 1/log X)^2
  let u := X / (r * U)
  let v := X / U
  have hr : 1 ≤ r := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hu' : 0 < u := by unfold u; positivity
  have hvu : v = r * u := by unfold u v; field_simp
  have hsmall : (v - u) * log X ≤ 3 * u := by
    rw [hvu, ← sub_one_mul, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ hu'.le
    unfold r
    field_simp
    nlinarith
  have hv : 2 * v < 1 := by
    unfold v
    rw [← mul_div_assoc, div_lt_one hu0]
    exact hu
  have huv : u ≤ v := hvu.symm ▸ le_mul_of_one_le_left hu'.le hr
  have hshort : v ≤ 2 * u := by
    nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr huv)]
  have hbound : ∀ i ∈ s, u ≤ X / modulus i ∧ X / modulus i ≤ v := by
    intro i hi
    obtain ⟨h1,h2⟩ := hm i hi
    exact ⟨div_le_div_of_nonneg_left hx0.le (hu0.trans_le h1) h2,
      div_le_div_of_nonneg_left hx0.le hu0 h1⟩
  apply (moving_interval_bound s z (fun i => X / modulus i) hu'.le huv hshort hv hbound hd).trans
  apply add_le_add le_rfl
  rw [le_div_iff₀ hl0]
  have hs : (s.card : ℝ) * u ≤ ∑ i ∈ s, X / modulus i := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => (hbound i hi).1
  linarith only [hs, mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) s.card)]

end PrimeFactors
