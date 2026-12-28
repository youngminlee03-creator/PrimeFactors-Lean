import PrimeFactors.Separation

/-! The finite expansion in Lemma 3.2, indexed by a row (u,j), residue
class c, integer t, and pair (Q,r). -/

noncomputable section
namespace PrimeFactors
open Finset

abbrev Slot := ℕ × ℕ × ℤ × (ℕ × ℕ)

private abbrev RowIndex := Σ _ : ℕ, Σ _ : ℕ, ℤ × (ℕ × ℕ)

private def flattenSlot : RowIndex ↪ Slot where
  toFun x := (x.1, x.2.1, x.2.2)
  inj' := by
    intro a b h
    exact congrArg (fun x : Slot => (⟨x.1, x.2.1, x.2.2⟩ : RowIndex)) h

/-- All summands, including any entries on which the row weight vanishes. -/
def slots (n : ℕ) (r : ℕ → Row) (B : ℝ) : Finset Slot :=
  ((range n).sigma fun i => (r i).classes.sigma fun c =>
    correlationInterval B ×ˢ (r i).indices c).map flattenSlot

def slotValue (r : ℕ → Row) (x : Slot) : ℂ :=
  (r x.1).A x.2.1 x.2.2.1 * (r x.1).V x.2.2.2 x.2.2.1

theorem mem_slots {n : ℕ} {r : ℕ → Row} {B : ℝ} {x : Slot} :
    x ∈ slots n r B ↔ x.1 ∈ range n ∧ x.2.1 ∈ (r x.1).classes ∧
      x.2.2.1 ∈ correlationInterval B ∧ x.2.2.2 ∈ (r x.1).indices x.2.1 := by
  change flattenSlot ⟨x.1, x.2.1, x.2.2⟩ ∈ slots n r B ↔ _
  rw [slots, mem_map', mem_sigma, mem_sigma, mem_product]

theorem sum_slots (n : ℕ) (r : ℕ → Row) (B : ℝ) :
    (∑ x ∈ slots n r B, slotValue r x) = ∑ i ∈ range n, (r i).total B := by
  rw [slots, sum_map, sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_sigma, Row.total]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  rfl

/-- An injective assignment of the original terms to the rows gives exactly
the same total if all unassigned entries have weight zero. -/
theorem sum_slots_of_injection {ι : Type} (s : Finset ι) (n : ℕ) (r : ℕ → Row) (B : ℝ)
    (φ : ι → Slot) (hφ : Set.InjOn φ ↑s) (hm : ∀ a ∈ s, φ a ∈ slots n r B)
    (hz : ∀ x ∈ slots n r B, x ∉ s.image φ → slotValue r x = 0) :
    (∑ a ∈ s, slotValue r (φ a)) = ∑ i ∈ range n, (r i).total B := by
  rw [← sum_slots, ← sum_image hφ]
  refine sum_subset ?_ hz
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  exact hm a ha

end PrimeFactors
end
