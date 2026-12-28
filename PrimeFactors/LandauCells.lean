import PrimeFactors.LandauBase
open MeasureTheory ZSpan ZLattice Set Metric Module
open scoped Pointwise symmDiff

noncomputable section
namespace PrimeFactors

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem landau_cells (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s : Set E, Bornology.IsBounded s → ∃ U : Set E,
      volume U < ⊤ ∧ volume.real U = (Nat.card ↥(s ∩ (L : Set E)) : ℝ) * covolume L ∧
      ∀ x ∈ U ∆ s, ∃ y : E, dist x y ≤ R ∧ ((x ∈ s ∧ y ∉ s) ∨ (x ∉ s ∧ y ∈ s)) := by
  classical
  let b := Free.chooseBasis ℤ L
  let e := b.ofZLatticeBasis ℝ
  let F := fundamentalDomain e
  have he : Submodule.span ℤ (Set.range e) = L := b.ofZLatticeBasis_span ℝ
  have hF := fundamentalDomain_isBounded e
  have hvol : volume.real F = covolume L :=
    (covolume_eq_measure_fundamentalDomain L volume (ZLattice.isAddFundamentalDomain b volume)).symm
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall (0:E)).mp hF
  refine ⟨max R 0,le_max_right _ _,?_⟩
  intro s hs
  have hf : (s ∩ (L : Set E)).Finite := by rw [← he]; exact setFinite_inter e hs
  let A := hf.toFinset
  let G := fun v : E => (fun x => x + -v) ⁻¹' F
  have hv (v : E) : volume (G v) = volume F := measure_preimage_add_right _ _ _
  have ht (v : E) : volume (G v) < ⊤ := (hv v).trans_lt hF.measure_lt_top
  have hm (v : E) : MeasurableSet (G v) :=
    (fundamentalDomain_measurableSet e).preimage (by fun_prop)
  have huniq {x v : E} (hv₁ : v ∈ L) (hv₂ : x ∈ G v) : v = (ZSpan.floor e x : E) := by
    have hh := fract_eq_self (b := e) |>.mpr (show x + -v ∈ F from hv₂)
    rw [fract_add_ZSpan e x (show -v ∈ Submodule.span ℤ (Set.range e) by rw [he]; exact L.neg_mem hv₁),
      fract_apply] at hh
    exact (neg_injective (add_left_cancel (show x + -v = x + -(ZSpan.floor e x : E) by
      simpa only [sub_eq_add_neg] using hh.symm)))
  have ha {v : E} : v ∈ A ↔ v ∈ s ∧ v ∈ L := hf.mem_toFinset
  have hd : (A : Set E).PairwiseDisjoint G := by
    intro v hv w hw hn
    exact Set.disjoint_left.mpr fun x hx hy =>
      hn ((huniq (ha.mp hv).2 hx).trans (huniq (ha.mp hw).2 hy).symm)
  refine ⟨⋃ v ∈ A, G v, measure_biUnion_lt_top A.finite_toSet (fun v _ => ht v),?_,?_⟩
  · rw [measureReal_biUnion_finset hd (fun v _ => hm v) (fun v _ => (ht v).ne)]
    have hvg (v : E) : volume.real (G v) = covolume L :=
      (congrArg ENNReal.toReal (hv v)).trans hvol
    have hc : A.card = Nat.card ↥(s ∩ (L : Set E)) := by
      rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset A, Set.Finite.coe_toFinset]
    simp only [hvg, Finset.sum_const, nsmul_eq_mul, hc]
  intro x hx
  let y := (ZSpan.floor e x : E)
  have hy : y ∈ L := by rw [← he]; exact (ZSpan.floor e x).property
  have hz : x ∈ G y := by
    change x + -y ∈ F
    rw [← sub_eq_add_neg]
    exact fract_mem_fundamentalDomain e x
  refine ⟨y,?_,?_⟩
  · rw [dist_eq_norm, sub_eq_add_neg]
    exact (show ‖x + -y‖ ≤ R by simpa using (mem_closedBall.mp (hR hz))).trans (le_max_left _ _)
  rcases Set.mem_symmDiff.mp hx with ⟨h,hx⟩|⟨hx,h⟩
  · obtain ⟨v,hv,hv'⟩ := Set.mem_iUnion₂.mp h
    exact Or.inr ⟨hx,by rw [← (show v = y from huniq (ha.mp hv).2 hv')]; exact (ha.mp hv).1⟩
  · exact Or.inl ⟨hx,fun h' => h (Set.mem_iUnion₂.mpr ⟨y,ha.mpr ⟨h',hy⟩,hz⟩)⟩

end PrimeFactors
