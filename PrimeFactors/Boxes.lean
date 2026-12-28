import PrimeFactors.Samples
import PrimeFactors.Partition
import PrimeFactors.RootCounts
import PrimeFactors.Tail

/-! Partition the actual samples of §2. Counts include all distinct prime
tuples even when different tuples give the same normalized root. -/
noncomputable section
namespace PrimeFactors
open Real Filter Topology Finset

abbrev Sample := Σ _ : ℕ × Finset ℕ, ℕ
def pCoord (i : Sample) : ℝ := i.1.1
def qCoord (i : Sample) : ℝ := (∏ p ∈ i.1.2, p : ℕ)
def mCoord (i : Sample) : ℝ := modulus i.1
def location (i : Sample) : ℝ := i.2 / mCoord i
def cell (X : ℝ) := bucketPair X pCoord qCoord
def boxes (s : Finset Sample) (X : ℝ) := s.image (cell X)
def block (s : Finset Sample) (X : ℝ) (b : ℕ × ℕ) := s.filter fun i => cell X i = b

def sampleCount (s : Finset Sample) (X : ℝ) : ℝ :=
  ((s.filter (fun i => X < (i.2 : ℝ) ∧ (i.2 : ℝ) ≤ 2*X)).card : ℝ) / X
def sampleMass (s : Finset Sample) : ℝ := ∑ i ∈ s, 1 / mCoord i

theorem mem_sample_tuple {F : Polynomial ℤ} {d : ℕ} {X : ℝ} {i : Sample}
    (hi : i ∈ samples F d X) : i.1 ∈ tuples d X := (mem_sigma.mp hi).1

theorem location_bounds {F : Polynomial ℤ} {d : ℕ} {X : ℝ} {i : Sample}
    (hi : i ∈ samples F d X) : 0 ≤ location i ∧ location i < 1 := by
  have hp : 0 < mCoord i := Nat.cast_pos.mpr (modulus_pos (mem_sample_tuple hi))
  have ht : i.2 < modulus i.1 := mem_range.mp (mem_filter.mp (mem_sigma.mp hi).2).1
  exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_lt_one hp).mpr (Nat.cast_lt.mpr ht)⟩

theorem boxes_card {F : Polynomial ℤ} {d : ℕ} {X : ℝ} (hd : 2 ≤ d)
    (hx : 1 < X) (hl : 3 ≤ log X) :
    ((boxes (samples F d X) X).card : ℝ) ≤ 25 * log X ^ 4 :=
  bucketPair_card _ _ _ hl
    (fun _ h => (tuple_bounds hd hx (mem_sample_tuple h)).1)
    (fun _ h => (tuple_bounds hd hx (mem_sample_tuple h)).2)

theorem count_sum (s : Finset Sample) (X : ℝ) :
    (∑ b ∈ boxes s X, sampleCount (block s X b) X) = sampleCount s X := by
  simp only [sampleCount, block, ← sum_boole, div_eq_mul_inv, ← sum_mul]
  congr 1
  exact sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem (cell X) hi) _

theorem mass_sum (s : Finset Sample) (X : ℝ) :
    (∑ b ∈ boxes s X, sampleMass (block s X b)) = sampleMass s :=
  sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem (cell X) hi) _

theorem block_size {F : Polynomial ℤ} {d : ℕ} {X : ℝ} (hd : 2 ≤ d)
    (hx : 1 < X) (hl : 3 ≤ log X)
    {b : ℕ × ℕ} {i : Sample} (hi : i ∈ block (samples F d X) X b) :
    bucketBase X b ≤ mCoord i ∧ mCoord i < binRatio X ^ 2 * bucketBase X b := by
  obtain ⟨hs,hb⟩ := mem_filter.mp hi
  obtain ⟨hp,hQ⟩ := tuple_bounds hd hx (mem_sample_tuple hs)
  rw [mCoord,modulus,Nat.cast_mul]
  exact bucket_product hl hp.1 hQ.1 hb

theorem base_large {F : Polynomial ℤ} {d : ℕ} {X : ℝ} (hd : 2 ≤ d)
    (hx : 1 < X) (hl : 3 ≤ log X)
    (hm : ∀ a ∈ tuples d X, 8 * X < (modulus a : ℝ))
    {b : ℕ × ℕ} (hb : b ∈ boxes (samples F d X) X) : 2 * X < bucketBase X b := by
  obtain ⟨i,hi,hb⟩ := mem_image.mp hb
  have hi' := block_size hd hx hl (F := F) (i := i) (b := b) (mem_filter.mpr ⟨hi,hb⟩)
  have hpos := zero_lt_one.trans (binRatio_gt_one hl)
  have hbase : 0 < bucketBase X b := by unfold bucketBase; positivity
  have hu : binRatio X ≤ 2 := by
    unfold binRatio
    have : 1 / log X ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hr : binRatio X ^ 2 ≤ 4 := by nlinarith
  have hi'' : 8*X < mCoord i := hm _ (mem_sample_tuple hi)
  linarith only [hi'.2, hi'', mul_le_mul_of_nonneg_right hr hbase.le]

end PrimeFactors
