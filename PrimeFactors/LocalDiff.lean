import PrimeFactors.Iteration
import PrimeFactors.Poles

/-!
# The local additive phase under repeated differences in Lemma 3.3

The excluded set contains every original denominator root and its required
translates. It can strictly contain the support of the partial fractions,
since cancellation leaves the original zero convention in force.
-/

noncomputable section
namespace PrimeFactors
open Finset
open scoped ComplexConjugate

variable {K : Type*} [Field K]

def poleSum (s : Finset K) (f : K → K) (x : K) : K := ∑ z ∈ s, f z / (x - z)

/-- Enlarging the summation set by terms with zero coefficient preserves the sum. -/
theorem poleSum_of_subset {s e : Finset K} {f : K → K} (hs : s ⊆ e)
    (hf : ∀ x, x ∉ s → f x = 0) (x : K) : poleSum s f x = poleSum e f x := by
  apply sum_subset hs
  intro z _ hz
  rw [hf z hz, zero_div]

variable [DecidableEq K]

def localWave (χ : K → ℂ) (s : Finset K) (f : K → K) (t : ℤ) : ℂ :=
  if (t : K) ∈ s then 0 else χ (poleSum s f (t : K))

private def shiftedBad (s : Finset K) (v : K) := s ∪ s.image (fun z => z - v)

private theorem mem_shiftedBad (s : Finset K) (v x : K) :
    x ∈ shiftedBad s v ↔ x ∈ s ∨ x + v ∈ s := by
  rw [shiftedBad, mem_union, mem_image]
  constructor
  · rintro (h | ⟨y, hy, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by rwa [sub_add_cancel])
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨x + v, h, add_sub_cancel_right _ _⟩

private theorem shiftedBad_card (s : Finset K) (v : K) :
    (shiftedBad s v).card ≤ s.card * 2 := by
  rw [shiftedBad, Nat.mul_two]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

private theorem shifted_support (s : Finset K) (f : K → K) (hf : ∀ x, x ∉ s → f x = 0)
    (v x : K) (hx : x ∉ shiftedBad s v) : residueDiff f v x = 0 := by
  rw [mem_shiftedBad, not_or] at hx
  rw [residueDiff, hf _ hx.2, hf _ hx.1, sub_zero]

/-- The translated partial fraction at z now has its pole at z-v. -/
private theorem shifted_poleSum (s : Finset K) (f : K → K) (hf : ∀ x, x ∉ s → f x = 0)
    (v x : K) : poleSum (shiftedBad s v) (fun z => f (z + v)) x = poleSum s f (x + v) := by
  have hsub : s.image (fun z => z - v) ⊆ shiftedBad s v := subset_union_right
  have hzero (z : K) (hz : z ∉ s.image (fun y => y - v)) : f (z + v) = 0 :=
    hf _ (fun h => hz (mem_image.mpr ⟨z + v, h, add_sub_cancel_right _ _⟩))
  rw [← poleSum_of_subset hsub hzero, poleSum, poleSum, sum_image]
  · refine sum_congr rfl fun z _ => ?_
    rw [sub_add_cancel, show x - (z - v) = x + v - z by ring]
  · exact fun _ _ _ _ h => sub_left_inj.mp h

private theorem poleSum_difference (s : Finset K) (f : K → K) (hf : ∀ x, x ∉ s → f x = 0)
    (v x : K) : poleSum (shiftedBad s v) (residueDiff f v) x =
      poleSum s f (x + v) - poleSum s f x := by
  have hsub : s ⊆ shiftedBad s v := subset_union_left
  rw [← shifted_poleSum s f hf v x, poleSum_of_subset hsub hf x]
  simp only [poleSum, residueDiff, sub_div, sum_sub_distrib]

private theorem mulDiff_localWave (χ : K → ℂ) (hχ : ∀ x y, χ (x-y) = χ x * conj (χ y))
    (s : Finset K) (f : K → K) (hf : ∀ x, x ∉ s → f x = 0) (v : ℤ) :
    mulDiff v (localWave χ s f) =
      localWave χ (shiftedBad s (v : K)) (residueDiff f (v : K)) := by
  funext t
  simp only [mulDiff, localWave, Int.cast_add, mem_shiftedBad, poleSum_difference s f hf, hχ]
  by_cases h : (t : K) ∈ s
  · simp [h]
  · by_cases h' : (t : K) + (v : K) ∈ s <;> simp [h, h']

/-- Each multiplicative difference transforms the phase coefficients by
`residueDiff` and at most doubles the number of excluded points. -/
theorem iterDiff_localWave (χ : K → ℂ) (hχ : ∀ x y, χ (x-y) = χ x * conj (χ y))
    (s : Finset K) (f : K → K) (hf : ∀ x, x ∉ s → f x = 0) (vs : List ℤ) :
    ∃ e : Finset K, e.card ≤ s.card * 2 ^ vs.length ∧
      (∀ x, x ∉ e → ((vs.map (fun v : ℤ => (v : K))).foldl residueDiff f) x = 0) ∧
      iterDiff vs (localWave χ s f) =
        localWave χ e ((vs.map (fun v : ℤ => (v : K))).foldl residueDiff f) := by
  induction vs generalizing s f with
  | nil => exact ⟨s, by simp, hf, rfl⟩
  | cons v vs ih =>
    obtain ⟨e, hc, he, hw⟩ := ih (shiftedBad s (v : K)) (residueDiff f (v : K))
      (shifted_support s f hf (v : K))
    refine ⟨e, ?_, he, ?_⟩
    · rw [List.length_cons, pow_succ', ← Nat.mul_assoc]
      exact hc.trans (Nat.mul_le_mul_right _ (shiftedBad_card _ _))
    · change iterDiff vs (mulDiff v (localWave χ s f)) = _
      rw [mulDiff_localWave χ hχ s f hf v]
      exact hw

/-- The extra excluded residues, including any cancellations, cost at most
one each. Distinct representatives in the first period stay distinct in K. -/
theorem localWave_remove {p : ℕ} [CharP K p] (χ : K → ℂ) (hn : ∀ x, ‖χ x‖ = 1)
    {s e : Finset K} {f : K → K} (hs : s ⊆ e) (hf : IsPoleSupport f s) :
    ‖∑ i ∈ range p, localWave χ e f (i : ℤ)‖ ≤
      ‖∑ i ∈ range p, localWave χ s f (i : ℤ)‖ + (e.card : ℝ) := by
  have hzero (x : K) (hx : x ∉ s) : f x = 0 := by
    by_contra h
    exact hx ((hf x).mpr h)
  have hterm (i : ℕ) : ‖localWave χ e f (i : ℤ) - localWave χ s f (i : ℤ)‖ ≤
      if (i : K) ∈ e then (1 : ℝ) else 0 := by
    simp only [localWave, Int.cast_natCast, poleSum_of_subset hs hzero]
    by_cases hi : (i : K) ∈ e
    · by_cases hj : (i : K) ∈ s <;> simp [hi, hj, hn]
    · have hj : (i : K) ∉ s := fun h => hi (hs h)
      simp [hi, hj]
  rw [add_comm]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ le_rfl)
  rw [← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (fun i _ => hterm i)).trans ?_
  rw [sum_boole]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun i : ℕ => (i : K)) (fun _ hi => (mem_filter.mp hi).2) ?_
  intro i hi j hj hij
  exact CharP.natCast_injOn_Iio K p (mem_range.mp (mem_filter.mp hi).1)
    (mem_range.mp (mem_filter.mp hj).1) hij

end PrimeFactors
end
