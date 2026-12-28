import PrimeFactors.LandauChart
import PrimeFactors.LandauGrid

/-! Cover the boundary of the unit region by combining all the coordinate
faces of the charts, one pair of faces per parameter and choice of signs. -/

noncomputable section
namespace PrimeFactors
namespace Landau

open NumberField NumberField.mixedEmbedding Finset
open scoped Classical

private theorem cover_of_finite {A E : Type} [Fintype A] [MetricSpace E]
    {s : Set E} {n : ℕ} (S : A → Set E) (hS : ∀ z ∈ frontier s, ∃ a, z ∈ S a)
    (hc : ∀ a : A, ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ r : ℝ, 1 ≤ r → ∃ t : Finset E,
      (t.card : ℝ) ≤ C * r ^ (n - 1) ∧ ∀ z ∈ S a, ∃ y ∈ t, dist z y ≤ M / r) :
    BoundaryCover s n := by
  choose C M hc using hc
  have hC (a : A) : 0 < C a := (hc a).1
  have hM (a : A) : 0 < M a := (hc a).2.1
  have hC' : 0 ≤ ∑ a, C a := sum_nonneg fun a _ => (hC a).le
  have hM' : 0 ≤ ∑ a, M a := sum_nonneg fun a _ => (hM a).le
  refine ⟨(∑ a, C a) + 1, (∑ a, M a) + 1, by positivity, by positivity, ?_⟩
  intro r hr
  have hr' := zero_lt_one.trans_le hr
  choose t ht using (fun a : A => (hc a).2.2 r hr)
  refine ⟨univ.biUnion t, ?_, ?_⟩
  · refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum, add_mul, sum_mul]
    exact (sum_le_sum (fun a _ => (ht a).1)).trans (le_add_of_nonneg_right (by positivity))
  · intro z hz
    obtain ⟨a,ha⟩ := hS z hz
    obtain ⟨y, hy, hdist⟩ := (ht a).2 z ha
    refine ⟨y, mem_biUnion.mpr ⟨a, mem_univ _, hy⟩, hdist.trans ?_⟩
    refine div_le_div_of_nonneg_right ?_ hr'.le
    exact (single_le_sum (f := M) (fun i _ => (hM i).le) (mem_univ a)).trans
      (le_add_of_nonneg_right zero_le_one)

theorem cover_region (K : Type) [Field K] [NumberField K] :
    BoundaryCover (region K) (Module.finrank ℝ (euclidean.mixedSpace K)) := by
  rw [euclidean.finrank, ← card_Ix]
  let A := Signs K × Ix K × Bool
  let endpoint : Bool → ℝ := fun b => if b then 0 else 1
  let S : A → Set (euclidean.mixedSpace K) := fun a =>
    {z | ∃ x : Ix K → ℝ, x ∈ Set.Icc (fun _ => (-4:ℝ)) (fun _ => (4:ℝ)) ∧
      x a.2.1 = endpoint a.2.2 ∧ chart a.1 x = z}
  apply cover_of_finite S
  · intro z hz
    obtain ⟨σ, x, hx, he, i, hi⟩ := chart_frontier hz
    obtain ⟨b,hb⟩ : ∃ b, x i = endpoint b := hi.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
    exact ⟨(σ,i,b), x,hx,hb,he⟩
  · intro a
    obtain ⟨L,hL⟩ := chart_lipschitz a.1
    obtain ⟨C,M,hC,hM,h⟩ := face_cover hL a.2.1 (endpoint a.2.2)
    refine ⟨C,M,hC,hM,fun r hr => ?_⟩
    obtain ⟨t,ht,hmem⟩ := h r hr
    refine ⟨t,ht,?_⟩
    rintro _ ⟨x,hx,he,rfl⟩
    exact hmem x hx he

end Landau
end PrimeFactors
