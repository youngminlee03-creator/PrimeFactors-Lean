import PrimeFactors.RowChoice
import PrimeFactors.RightCount

/-! Applying the bad-prime count to the constructed assignment. -/
noncomputable section
namespace PrimeFactors
open Finset Real NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {d : ℕ} {B c M C X : ℝ}
    {θ : 𝓞 K} {F : Polynomial ℤ} {a : Assignment} {s : Finset Sample} {b : ℕ × ℕ}

theorem Assignment.fits_mono (h : a.fits s B M d) (hB : 1 ≤ B) (hC : M ≤ C) :
    a.fits s B C d := by
  intro x hx
  obtain ⟨hl,ht,hb,hj,hm,hg,hsize⟩ := h x hx
  exact ⟨hl,ht,hb,hj,hm,hg,hsize.trans (mul_le_mul_of_nonneg_right hC
    (rpow_pos_of_pos (zero_lt_one.trans_le hB) _).le)⟩

theorem Assignment.kept_bound (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hx : 1 < X) (hl : 3 ≤ log X)
    (hlarge : (F.leadingCoeff.natAbs : ℝ) < X ^ lowerExp d)
    (hB : 1 < boxB d X b) (hC : (F.leadingCoeff.natAbs : ℝ)*M ≤ boxB d X b)
    (hc : 0 ≤ c)
    (hs : s = block (samples F d X) X b)
    (hf : a.fits s (boxB d X b) M d)
    (hn : (a.n : ℝ) ≤ rowCoeff d c * boxB d X b ^ ((d : ℝ)-1))
    (hr : ∀ l ∈ range a.n, fromShort θ F.leadingCoeff d (boxB d X b) c M (a.row l)) :
    ((s \ a.kept s).card : ℝ) ≤ discardCoeff d (rowCoeff d c) *
      boxB d X b ^ ((d:ℝ) - 0.48) * boxY d X b := by
  have hlead : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun h =>
    (by rw [h, Polynomial.natDegree_zero] at hdeg; omega)
  let D := fun p r : ℕ => ((a.row (a.idx (p,r))).b : ℤ)
  let get := fun l => ((a.row l).b : ℤ)
  have hK : 0 ≤ rowCoeff d c := by unfold rowCoeff; positivity
  have he : a.kept s = retained s D := by
    ext i
    simp only [kept,retained,mem_filter,sampleParameter,D,leftRoot,Int.natAbs_natCast]
  rw [he]
  refine discarded_count D hd hdeg hx hl hlarge hB hC hK (by rw [hs]) ?_ ?_
  · intro i hi
    have hl' := (hf _ (mem_image_of_mem leftRoot hi)).1
    obtain ⟨p,r,t,j,U,hU,heq⟩ := hr _ (mem_range.mpr hl')
    have hsize := shortRow_size hlead hU
    change ((a.row (a.idx (leftRoot i))).b : ℤ) ≠ 0 ∧
      |(((a.row (a.idx (leftRoot i))).b : ℤ) : ℝ)| ≤ _
    rw [heq,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact ⟨Int.natCast_ne_zero.mpr hsize.1.ne',hsize.2.1⟩
  · have hsub : s.image (sampleParameter D) ⊆ (range a.n).image get := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨a.idx (leftRoot i),mem_range.mpr (hf _ (mem_image_of_mem _ hi)).1,rfl⟩
    exact (Nat.cast_le.mpr ((card_le_card hsub).trans (card_image_le.trans
      (card_range a.n).le))).trans hn

theorem Assignment.row_j_coprime (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hx : 1 < X) (hl : 3 ≤ log X)
    (hlarge : (F.leadingCoeff.natAbs : ℝ) < X ^ lowerExp d)
    (hc : c < boxB d X b ^ (0.48 : ℝ))
    (hs : s = block (samples F d X) X b)
    (hf : a.fits s (boxB d X b) M d)
    (hr : ∀ l ∈ range a.n, fromShort θ F.leadingCoeff d (boxB d X b) c M (a.row l))
    (i : Sample) (hi : i ∈ a.kept s) :
    IsCoprime (a.row (a.idx (leftRoot i))).j (rightMod i : ℤ) := by
  have hi' := (Assignment.kept_info hi).1
  have hl' := (hf _ (mem_image_of_mem leftRoot hi')).1
  obtain ⟨p,r,t,j,U,hU,heq⟩ := hr _ (mem_range.mpr hl')
  subst s
  have hy := right_root_data hd hdeg hx hl hlarge (mem_image_of_mem rightRoot hi')
  have hQ := (sample_crt hd hx (mem_filter.mp hi').1).2.1
  rw [heq,Int.isCoprime_iff_gcd_eq_one,Int.gcd_eq_natAbs,Int.natAbs_natCast]
  change Nat.Coprime j.natAbs (rightMod i)
  apply Nat.coprime_of_dvd'
  intro q hq hqj hqQ
  have hq' := (hy.2.2.1 q (Nat.mem_primeFactors.mpr ⟨hq,hqQ,hQ.ne'⟩)).1
  have hle := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hU.j_ne) hqj)
  rw [Int.cast_natAbs,Int.cast_abs] at hle
  exact ((hc.trans_le hq').not_ge (hle.trans hU.j_bound)).elim

theorem actual_assignment (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hx : 1 < X) (hl : 3 ≤ log X) (hc : 0 ≤ c) (hcl : c < X ^ lowerExp d)
    (hshort : ∀ (B : ℝ) (p : ℕ) (r : ℤ), 1 ≤ B → B ^ d ≤ p → (p : ℝ) < 2 * B ^ d →
      c < p → p.Prime → (p : ℤ) ∣ F.eval r →
      ∃ (t j : ℤ) (U : Polynomial ℤ), ShortParameters θ d B p (F.leadingCoeff * r) c M t j U)
    (b : ℕ × ℕ) :
    let s := block (samples F d X) X b
    let B := boxB d X b
    ∃ a : Assignment, a.fits s B M d ∧
      (a.n : ℝ) ≤ rowCoeff d c * B ^ ((d : ℝ)-1) ∧
      ∀ l ∈ range a.n, fromShort θ F.leadingCoeff d B c M (a.row l) := by
  have hlead : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun h =>
    (by rw [h, Polynomial.natDegree_zero] at hdeg; omega)
  apply index_rows hd hlead (boxB_ge_one hd hx b) hc
  intro x hx'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
  have him := (mem_filter.mp hi).1
  obtain ⟨hp,_,_,hr,_⟩ := sample_crt hd hx him
  have hlo := (mem_tuples.mp (mem_sample_tuple him)).1.2.1
  have hcl' := hcl.trans_le ((range_bounds hd hx).2.1.trans ((range_bounds hd hx).2.2.1.trans hlo))
  exact hshort _ _ _ (boxB_ge_one hd hx b) (sample_floor hd hx hl hi).1
    (block_coordinate_bounds hd hx hl hi).1 hcl' hp (mem_rootResidues.mp hr).2

end PrimeFactors
