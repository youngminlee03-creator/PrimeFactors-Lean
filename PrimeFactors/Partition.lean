import PrimeFactors.Mean

/-!
# Geometric partition for Proposition 2.1

Use a common geometric grid beginning at 1. Intersecting each cell
with the prescribed ranges shortens the two boundary cells. The image
of a finite sample indexes just the occupied rectangles.
-/

noncomputable section
namespace PrimeFactors

open Real Finset

def binRatio (X : ℝ) : ℝ := 1 + 1 / log X

def bucket (X z : ℝ) : ℕ := ⌊log z / log (binRatio X)⌋₊

def bucketPair {ι : Type*} (X : ℝ) (p Q : ι → ℝ) (x : ι) : ℕ × ℕ :=
  (bucket X (p x), bucket X (Q x))

def bucketBase (X : ℝ) (k : ℕ × ℕ) : ℝ := binRatio X ^ k.1 * binRatio X ^ k.2

theorem binRatio_gt_one {X : ℝ} (hl : 3 ≤ log X) : 1 < binRatio X :=
  lt_add_of_pos_right _ (one_div_pos.mpr (by linarith))

/-- Each coordinate belongs to the half-open interval determined by its index. -/
theorem bucket_mem {X z : ℝ} (hl : 3 ≤ log X) (hz : 1 ≤ z) :
    binRatio X ^ bucket X z ≤ z ∧ z < binRatio X * binRatio X ^ bucket X z := by
  have hr := binRatio_gt_one hl
  have hr0 := zero_lt_one.trans hr
  have hlog := log_pos hr
  have hz0 := zero_lt_one.trans_le hz
  constructor
  · rw [← log_le_log_iff (pow_pos hr0 _) hz0, log_pow]
    exact (le_div_iff₀ hlog).mp (Nat.floor_le (div_nonneg (log_nonneg hz) hlog.le))
  · rw [← pow_succ', ← log_lt_log_iff hz0 (pow_pos hr0 _), log_pow, Nat.cast_succ]
    exact (div_lt_iff₀ hlog).mp (Nat.lt_floor_add_one _)

/-- The logarithmic spacing is at least 1/(log X + 1). -/
private lemma log_binRatio_lower {X : ℝ} (hl : 3 ≤ log X) :
    1 / (log X + 1) ≤ log (binRatio X) := by
  have hx : 0 < log X := by linarith
  have hr := zero_lt_one.trans (binRatio_gt_one hl)
  have h := log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [log_inv] at h
  have he : 1 / (log X + 1) = 1 - (binRatio X)⁻¹ := by
    unfold binRatio
    field_simp
    ring
  linarith

theorem bucket_bound {X z : ℝ} (hl : 3 ≤ log X) (hz : 1 ≤ z) (hu : z ≤ X ^ 2) :
    (bucket X z : ℝ) ≤ 4 * log X ^ 2 := by
  have hx : 0 < log X := by linarith
  have hr := log_pos (binRatio_gt_one hl)
  have hlog := log_le_log (zero_lt_one.trans_le hz) hu
  rw [log_pow, Nat.cast_ofNat] at hlog
  calc
    (bucket X z : ℝ) ≤ log z / log (binRatio X) :=
      Nat.floor_le (div_nonneg (log_nonneg hz) hr.le)
    _ ≤ 2 * log X / log (binRatio X) := div_le_div_of_nonneg_right hlog hr.le
    _ ≤ 2 * log X / (1 / (log X + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (log_binRatio_lower hl)
    _ ≤ 4 * log X ^ 2 := by
      rw [div_div_eq_mul_div, div_one]
      nlinarith

/-- Number of occupied rectangles, allowing repetition of either coordinate. -/
theorem bucketPair_card {ι : Type*} {X : ℝ} (s : Finset ι) (p Q : ι → ℝ)
    (hl : 3 ≤ log X) (hp : ∀ x ∈ s, 1 ≤ p x ∧ p x ≤ X ^ 2)
    (hQ : ∀ x ∈ s, 1 ≤ Q x ∧ Q x ≤ X ^ 2) :
    ((s.image (bucketPair X p Q)).card : ℝ) ≤ 25 * log X ^ 4 := by
  let N := ⌊4 * log X ^ 2⌋₊ + 1
  have h0 : 0 ≤ 4 * log X ^ 2 := by positivity
  have hm {z : ℝ} (hz : 1 ≤ z ∧ z ≤ X ^ 2) : bucket X z ∈ range N :=
    mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.le_floor_iff h0).mpr (bucket_bound hl hz.1 hz.2)))
  have hs : s.image (bucketPair X p Q) ⊆ range N ×ˢ range N := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    exact mem_product.mpr ⟨hm (hp x hx), hm (hQ x hx)⟩
  have hN : (N : ℝ) ≤ 5 * log X ^ 2 := by
    unfold N
    rw [Nat.cast_add_one]
    nlinarith [Nat.floor_le h0]
  calc
    _ ≤ ((range N ×ˢ range N).card : ℝ) := Nat.cast_le.mpr (card_le_card hs)
    _ = (N : ℝ) ^ 2 := by rw [card_product, card_range, Nat.cast_mul, sq]
    _ ≤ (5 * log X ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN _
    _ = 25 * log X ^ 4 := by ring

/-- Uniform product bounds for all pairs with a given index. -/
theorem bucket_product {X p Q : ℝ} {k : ℕ × ℕ}
    (hl : 3 ≤ log X) (hp : 1 ≤ p) (hQ : 1 ≤ Q)
    (hk : (bucket X p, bucket X Q) = k) :
    bucketBase X k ≤ p * Q ∧ p * Q < binRatio X ^ 2 * bucketBase X k := by
  subst k
  have hr := zero_lt_one.trans (binRatio_gt_one hl)
  obtain ⟨hp₁, hp₂⟩ := bucket_mem hl hp
  obtain ⟨hQ₁, hQ₂⟩ := bucket_mem hl hQ
  constructor
  · exact mul_le_mul hp₁ hQ₁ (pow_pos hr _).le (zero_le_one.trans hp)
  · refine (mul_lt_mul hp₂ hQ₂.le (zero_lt_one.trans_le hQ) (by positivity)).trans_eq ?_
    simp only [bucketBase]
    ring

end PrimeFactors
end
