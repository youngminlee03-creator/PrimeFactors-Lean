import PrimeFactors.Kernel

/-!
# Grid intervals for the trigonometric discrepancy estimate

The outer set also covers the two ends of the unit interval so that
grid points near the seam of the circle cannot contribute a large tail.
-/

noncomputable section
namespace PrimeFactors
open Finset Real

private def gridClosed (M : ℕ) (u v : ℝ) : Finset ℕ :=
  (range M).filter fun j => u ≤ grid M j ∧ grid M j ≤ v

/-- Count grid points in a closed interval using integer ceiling and floor. -/
private lemma gridClosed_card {M : ℕ} {u v : ℝ} (hm : 0 < M) (hu : 0 ≤ u) (huv : u ≤ v) :
    ((gridClosed M u v).card : ℝ) ≤ M * (v - u) + 1 := by
  have hm' : 0 < (M : ℝ) := Nat.cast_pos.mpr hm
  have hv := mul_nonneg (hu.trans huv) hm'.le
  have hs : gridClosed M u v ⊆ Icc ⌈u * M⌉₊ ⌊v * M⌋₊ := by
    intro j hj
    obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hj
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr ((le_div_iff₀ hm').mp hlo),
      (Nat.le_floor_iff hv).mpr ((div_le_iff₀ hm').mp hhi)⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card hs)) ?_
  rw [Nat.card_Icc]
  have hround : ⌈u * M⌉₊ ≤ ⌊v * M⌋₊ + 1 := by
    rw [Nat.ceil_le, Nat.cast_add_one]
    exact (mul_le_mul_of_nonneg_right huv hm'.le).trans (Nat.lt_floor_add_one _).le
  rw [Nat.cast_sub hround, Nat.cast_add_one]
  linarith only [Nat.floor_le hv, Nat.le_ceil (u * M)]

/-- The inner interval may be empty, including when its endpoints reverse. -/
private lemma grid_inside {M : ℕ} {u v : ℝ} (hm : 0 < M) (hu : 0 ≤ u) (hv : v < 1) :
    ∃ L : Finset ℕ, L ⊆ range M ∧ M * (v - u) - 1 ≤ (L.card : ℝ) ∧
      ∀ j ∈ L, u < grid M j ∧ grid M j ≤ v := by
  have hm' : 0 < (M : ℝ) := Nat.cast_pos.mpr hm
  rcases le_total v u with h | h
  · refine ⟨∅, empty_subset _, ?_, by simp⟩
    simp only [card_empty, Nat.cast_zero]
    linarith [mul_nonpos_of_nonneg_of_nonpos hm'.le (sub_nonpos.mpr h)]
  have h₀ := mul_nonneg hu hm'.le
  have h₁ := mul_nonneg (hu.trans h) hm'.le
  have hfloor := Nat.floor_mono (mul_le_mul_of_nonneg_right h hm'.le)
  refine ⟨Ioc ⌊u * M⌋₊ ⌊v * M⌋₊, ?_, ?_, ?_⟩
  · intro j hj
    have hlt : ⌊v * M⌋₊ < M :=
      (Nat.floor_lt h₁).mpr (by simpa using mul_lt_mul_of_pos_right hv hm')
    exact mem_range.mpr ((mem_Ioc.mp hj).2.trans_lt hlt)
  · rw [Nat.card_Ioc, Nat.cast_sub hfloor]
    linarith only [Nat.floor_le h₀, Nat.lt_floor_add_one (v * M)]
  · intro j hj
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hj
    exact ⟨(lt_div_iff₀ hm').mpr ((Nat.floor_lt h₀).mp hlo),
      (div_le_iff₀ hm').mpr ((Nat.le_floor_iff h₁).mp hhi)⟩

private lemma circle_upper {x t η : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (ht : η ≤ t) (ht' : t ≤ 1 - η) : |x - t| ≤ 1 - η := by
  rw [abs_le]
  constructor <;> linarith

/-- The two exceptional sets used to majorize and minorize an interval count
with a kernel concentrated in a circular neighborhood of radius η. -/
theorem grid_sets {M : ℕ} {a b η : ℝ} (hm : 0 < M) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b < 1) (hη : 0 < η) (hη' : η ≤ 1/2) :
    ∃ U L : Finset ℕ, U ⊆ range M ∧ L ⊆ range M ∧
      (U.card : ℝ) ≤ M * (b - a + 4 * η) + 4 ∧
      M * (b - a - 2 * η) - 2 ≤ (L.card : ℝ) ∧
      (∀ x : ℝ, 0 ≤ x → x < 1 → a < x ∧ x ≤ b → ∀ j ∈ range M, j ∉ U →
        η ≤ |x - grid M j| ∧ |x - grid M j| ≤ 1 - η) ∧
      (∀ x : ℝ, 0 ≤ x → x < 1 → ¬ (a < x ∧ x ≤ b) → ∀ j ∈ L,
        η ≤ |x - grid M j| ∧ |x - grid M j| ≤ 1 - η) := by
  let A := gridClosed M (max 0 (a - η)) (b + η)
  let B := gridClosed M 0 η
  let C := gridClosed M (1 - η) 1
  have hm' : 0 < (M : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨L, hL, hsize, hin⟩ := grid_inside (u := a + η) (v := b - η)
    hm (by linarith) (by linarith)
  refine ⟨A ∪ B ∪ C, L, ?_, hL, ?_, ?_, ?_, ?_⟩
  · exact union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  · have hA : (A.card : ℝ) ≤ M * ((b + η) - max 0 (a - η)) + 1 :=
      gridClosed_card hm (le_max_left _ _) (max_le (by linarith) (by linarith))
    have hB : (B.card : ℝ) ≤ M * (η - 0) + 1 := gridClosed_card hm le_rfl hη.le
    have hC : (C.card : ℝ) ≤ M * (1 - (1 - η)) + 1 :=
      gridClosed_card hm (by linarith) (by linarith)
    have hABC := (card_union_le (A ∪ B) C).trans (Nat.add_le_add_right (card_union_le A B) _)
    have hcard := Nat.cast_le (α := ℝ) |>.mpr hABC
    rw [Nat.cast_add, Nat.cast_add] at hcard
    have hclip := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (a - η)) hm'.le
    linarith only [hA, hB, hC, hcard, hclip]
  · linarith only [hsize]
  · intro x hx hx' hxab j hj hjU
    have hj0 : 0 ≤ grid M j := div_nonneg (Nat.cast_nonneg _) hm'.le
    have hj1 : grid M j ≤ 1 :=
      ((div_lt_one hm').mpr (Nat.cast_lt.mpr (mem_range.mp hj))).le
    constructor
    · by_contra! h
      obtain ⟨hlo, hhi⟩ := abs_lt.mp h
      have hjA : j ∈ A := mem_filter.mpr ⟨hj, max_le hj0 (by linarith [hxab.1]),
        by linarith [hxab.2]⟩
      exact hjU (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hjA))))
    · apply circle_upper hx hx'
      · by_contra! h
        have hjB : j ∈ B := mem_filter.mpr ⟨hj, hj0, h.le⟩
        exact hjU (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hjB))))
      · by_contra! h
        have hjC : j ∈ C := mem_filter.mpr ⟨hj, h.le, hj1⟩
        exact hjU (mem_union.mpr (Or.inr hjC))
  · intro x hx hx' hn j hj
    obtain ⟨hlo, hhi⟩ := hin j hj
    constructor
    · by_contra! h
      obtain ⟨h₁, h₂⟩ := abs_lt.mp h
      exact hn ⟨by linarith, by linarith⟩
    · exact circle_upper hx hx' (by linarith) (by linarith)

end PrimeFactors
end
