import PrimeFactors.BadCount

/-!
# Box scales and number of (u,j) pairs in §3

The extra half power in the lower bound on Y controls the cost of
splitting Q by its residue modulo aD.  The row count uses d−1 short
coefficients, together with a bounded integer cofactor.
-/
noncomputable section
namespace PrimeFactors
open Real Finset Filter

/-- The lower bound for Y after clipping the occupied rectangle. -/
theorem boxY_lower {F : Polynomial ℤ} {d : ℕ} {X : ℝ} {k : ℕ × ℕ}
    (hd : 2 ≤ d) (hx : 1 < X) (hl : 3 ≤ log X)
    (hk : k ∈ boxes (samples F d X) X) :
    boxB d X k ^ (((width d : ℝ) - 2) / 2 + 1 / 2) ≤ boxY d X k := by
  have hx0 := zero_lt_one.trans hx
  have hδ := delta_pos d
  have hs := scale_pos_cast d
  have hw : 2 ≤ (width d : ℝ) := by
    exact_mod_cast (show 2 ≤ width d by unfold width; omega)
  have hwδ : (width d : ℝ) * delta d ≤ 1 := by
    have hwle : (width d : ℝ) ≤ (scale d : ℝ) := by linarith [width_scale hd]
    have h := (saving_bounds d).2
    unfold saving at h
    linarith only [h, mul_le_mul_of_nonneg_right hwle hδ.le]
  refine (rpow_le_rpow (zero_le_one.trans (boxB_ge_one hd hx _))
    (boxB_upper hd hx hl hk) (by linarith only [hw])).trans (le_trans ?_ (le_max_right _ _))
  rw [← rpow_mul hx0.le]
  apply rpow_le_rpow_of_exponent_le hx.le
  unfold upperExp lowerExp
  field_simp
  linarith only [hwδ, hδ]

/-- A parameter of size at most C B^(d(d−1)/2) costs at most C Y / √B
residue classes. -/
theorem box_parameter_bound {F : Polynomial ℤ} {d : ℕ} {X C t : ℝ} {k : ℕ × ℕ}
    (hd : 2 ≤ d) (hx : 1 < X) (hl : 3 ≤ log X) (hC : 0 ≤ C)
    (hk : k ∈ boxes (samples F d X) X)
    (ht : t ≤ C * boxB d X k ^ (((width d : ℝ) - 2) / 2)) :
    t ≤ C * boxY d X k / boxB d X k ^ (1 / 2 : ℝ) := by
  have hB := zero_lt_one.trans_le (boxB_ge_one hd hx k)
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
  rw [mul_assoc, ← rpow_add hB]
  exact mul_le_mul_of_nonneg_left (boxY_lower hd hx hl hk) hC

/-- The ratio estimate for b = aD. -/
theorem box_parameter_ratio {F : Polynomial ℤ} {d : ℕ} {X C : ℝ} {k : ℕ × ℕ}
    {b : ℤ} (hd : 2 ≤ d) (hx : 1 < X) (hl : 3 ≤ log X) (hC : 0 ≤ C)
    (hk : k ∈ boxes (samples F d X) X)
    (hb : |(b : ℝ)| ≤ C * boxB d X k ^ (((width d : ℝ) - 2) / 2)) :
    |(b : ℝ)| / boxY d X k ≤ C * boxB d X k ^ (-(1 / 2) : ℝ) := by
  have hB := zero_lt_one.trans_le (boxB_ge_one hd hx k)
  have hY := (rpow_pos_of_pos hB _).trans_le (boxY_lower hd hx hl hk)
  rw [div_le_iff₀ hY, rpow_neg hB.le]
  exact (box_parameter_bound hd hx hl hC hk hb).trans_eq (by ring)

/-- The bound in the format needed for the classes in a row. -/
theorem box_classes_card {F : Polynomial ℤ} {d : ℕ} {X C : ℝ} {k : ℕ × ℕ}
    {b : ℤ} {s : Finset ℕ} (hd : 2 ≤ d) (hx : 1 < X) (hl : 3 ≤ log X) (hC : 0 ≤ C)
    (hk : k ∈ boxes (samples F d X) X)
    (hb : |(b : ℝ)| ≤ C * boxB d X k ^ (((width d : ℝ) - 2) / 2))
    (hs : s ⊆ range b.natAbs) :
    (s.card : ℝ) ≤ C * boxY d X k / boxB d X k ^ (1 / 2 : ℝ) := by
  refine box_parameter_bound hd hx hl hC hk ((Nat.cast_le.mpr (card_le_card hs)).trans ?_)
  rw [card_range, Int.cast_natAbs, Int.cast_abs]
  exact hb

private theorem pair_image_bound {α β : Type} [DecidableEq β] {C M : ℝ}
    {s : Finset α} {u : α → β} (j : α → ℤ) (hC : 0 ≤ C)
    (hu : ((s.image u).card : ℝ) ≤ M) (hj : ∀ i ∈ s, |(j i : ℝ)| ≤ C) :
    ((s.image (fun i => (u i, j i))).card : ℝ) ≤ M * (2 * C + 1) := by
  let J := Icc (-⌊C⌋) ⌊C⌋
  have hJ : (J.card : ℝ) ≤ 2 * C + 1 := by
    have h0 := Int.floor_nonneg.mpr hC
    rw [show J = Icc (-⌊C⌋) ⌊C⌋ from rfl, Int.card_Icc, ← Int.cast_natCast,
      Int.toNat_of_nonneg (by omega), Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_neg]
    linarith [Int.floor_le C]
  have hs : s.image (fun i => (u i, j i)) ⊆ s.image u ×ˢ J := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have h : |j i| ≤ ⌊C⌋ := Int.le_floor.mpr (by rw [Int.cast_abs]; exact hj i hi)
    exact mem_product.mpr ⟨mem_image_of_mem _ hi, mem_Icc.mpr (abs_le.mp h)⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product, Nat.cast_mul]
  exact mul_le_mul hu hJ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hu)

/-- A row key consists of u and j. The first part can be any function
of the d−1 nonconstant coefficients of the chosen polynomial. -/
theorem short_rows_card {α β : Type} [DecidableEq β] {d : ℕ} {B C : ℝ}
    {s : Finset α} (P : α → Polynomial ℤ) (u : α → β) (j : α → ℤ)
    (hd : 2 ≤ d) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hP : ∀ i ∈ s, (P i).natDegree < d ∧ ∀ n, |((P i).coeff n : ℝ)| ≤ 2 * B)
    (hu : ∀ i ∈ s, ∀ k ∈ s,
      P i - Polynomial.C ((P i).coeff 0) = P k - Polynomial.C ((P k).coeff 0) → u i = u k)
    (hj : ∀ i ∈ s, |(j i : ℝ)| ≤ C) :
    ((s.image (fun i => (u i, j i))).card : ℝ) ≤
      ((5 : ℝ) ^ (d - 1) * (2 * C + 1)) * B ^ ((d : ℝ) - 1) := by
  have h := short_polynomial_parameter_card P u hd hB hP hu
  exact (pair_image_bound j hC h hj).trans_eq (by ring)

/-- Vector form of the same row count. -/
theorem short_vector_rows_card {α β : Type} [DecidableEq β] {d : ℕ} {B C : ℝ}
    {s : Finset α} (v : α → Fin (d - 1) → ℤ) (u : α → β) (j : α → ℤ)
    (hd : 2 ≤ d) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hv : ∀ i ∈ s, ∀ n, |(v i n : ℝ)| ≤ 2 * B)
    (hu : ∀ i ∈ s, ∀ k ∈ s, v i = v k → u i = u k)
    (hj : ∀ i ∈ s, |(j i : ℝ)| ≤ C) :
    ((s.image (fun i => (u i, j i))).card : ℝ) ≤
      ((5 : ℝ) ^ (d - 1) * (2 * C + 1)) * B ^ ((d : ℝ) - 1) := by
  have h := short_parameter_card v u hB hv hu
  refine (pair_image_bound j hC h hj).trans_eq ?_
  rw [mul_pow, ← rpow_natCast B, Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  ring

end PrimeFactors
