import PrimeFactors.LandauCells
open MeasureTheory ZSpan ZLattice Set Metric Module
open scoped Pointwise symmDiff
noncomputable section
namespace PrimeFactors
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem near_frontier {s : Set E} {x y : E}
    (h : (x ∈ s ∧ y ∉ s) ∨ (x ∉ s ∧ y ∈ s)) :
    ∃ z ∈ frontier s, dist x z ≤ dist x y := by
  rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
  · obtain ⟨z,hz,he⟩ := exists_mem_frontier_infDist_compl_eq_dist hx
      (fun h => hy (h.symm ▸ (Set.mem_univ y)))
    exact ⟨z,hz,he.ge.trans (infDist_le_dist_of_mem hy)⟩
  · obtain ⟨z,hz,he⟩ := exists_mem_frontier_infDist_compl_eq_dist (show x ∈ sᶜ from hx)
      (fun h => (show y ∉ sᶜ from by simpa using hy) (h.symm ▸ (Set.mem_univ y)))
    rw [frontier_compl] at hz
    rw [compl_compl] at he
    exact ⟨z,hz,he.ge.trans (infDist_le_dist_of_mem hy)⟩

private theorem volume_error {s t u : Set E} (hs : volume s < ⊤) (ht : volume t < ⊤)
    (hu : volume u < ⊤) (h : s ∆ t ⊆ u) :
    |volume.real s - volume.real t| ≤ volume.real u := by
  have h₁ : s ⊆ t ∪ u := fun x hx =>
    or_iff_not_imp_left.mpr fun hn => h (Set.mem_symmDiff.mpr (.inl ⟨hx,hn⟩))
  have h₂ : t ⊆ s ∪ u := fun x hx =>
    or_iff_not_imp_left.mpr fun hn => h (Set.mem_symmDiff.mpr (.inr ⟨hx,hn⟩))
  have ha := (measureReal_mono (μ := volume) h₁
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨ht,hu⟩)).ne).trans
      (measureReal_union_le _ _)
  have hb := (measureReal_mono (μ := volume) h₂
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hs,hu⟩)).ne).trans
      (measureReal_union_le _ _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem lattice_bound [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : Set E} (hb : Bornology.IsBounded s) (_hm : MeasurableSet s)
    (hc : BoundaryCover s (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      |(Nat.card ↥((r • s) ∩ (L : Set E)) : ℝ) - volume.real s / ZLattice.covolume L *
        r ^ Module.finrank ℝ E| ≤ C * r ^ (Module.finrank ℝ E - 1) := by
  classical
  obtain ⟨C,M,hC,hM,h⟩ := hc
  obtain ⟨R,hR,hcell⟩ := landau_cells L
  let A := volume.real (closedBall (0:E) (R + M))
  have ha : 0 ≤ A := measureReal_nonneg
  have hv := ZLattice.covolume_pos L
  refine ⟨(C * (A+1)) / covolume L, by positivity, ?_⟩
  intro r hr
  have hr' := zero_lt_one.trans_le hr
  obtain ⟨t,ht,ht'⟩ := h r hr
  obtain ⟨U,hU,he,hx⟩ := hcell _ (hb.smul₀ r)
  let g := fun y : E => closedBall (r • y) (R + M)
  have hg : volume (⋃ y ∈ t, g y) < ⊤ :=
    measure_biUnion_lt_top t.finite_toSet fun y _ => measure_closedBall_lt_top
  have hcov : U ∆ (r • s) ⊆ ⋃ y ∈ t, g y := by
    intro x hmem
    obtain ⟨y,hy,hcross⟩ := hx x hmem
    have hin (w : E) : r⁻¹ • w ∈ s ↔ w ∈ r • s := by
      simpa only [smul_inv_smul₀ hr'.ne'] using
        (Set.smul_mem_smul_set_iff₀ hr'.ne' s (r⁻¹ • w)).symm
    obtain ⟨z,hz,hz'⟩ := near_frontier (s := s) (x := r⁻¹ • x) (y := r⁻¹ • y)
      (by simp only [hin]; exact hcross)
    obtain ⟨w,hw,hw'⟩ := ht' z hz
    refine Set.mem_iUnion₂.mpr ⟨w,hw,mem_closedBall.mpr ?_⟩
    have h₁ := mul_le_mul_of_nonneg_left hz' (norm_nonneg r)
    rw [← dist_smul₀, ← dist_smul₀,
      smul_inv_smul₀ hr'.ne', smul_inv_smul₀ hr'.ne'] at h₁
    refine (dist_triangle x (r • z) (r • w)).trans (add_le_add (h₁.trans hy) ?_)
    rw [dist_smul₀, Real.norm_of_nonneg hr'.le,mul_comm]
    exact (le_div_iff₀ hr').mp hw'
  have hball (y : E) : volume.real (g y) = A := by
    unfold g A Measure.real
    rw [Measure.addHaar_closedBall _ _ (by positivity : 0 ≤ R + M),
      Measure.addHaar_closedBall _ _ (by positivity : 0 ≤ R + M)]
  have herr := (volume_error hU (hb.smul₀ r).measure_lt_top hg hcov).trans
    (measureReal_biUnion_finset_le t g)
  rw [he, show volume.real (r • s) = r ^ finrank ℝ E * volume.real s by
      rw [Measure.real, Measure.addHaar_smul_of_nonneg _ hr'.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity),Measure.real]] at herr
  simp only [hball,Finset.sum_const,nsmul_eq_mul] at herr
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hv,
    ← abs_of_pos hv, ← abs_mul, abs_of_pos hv, sub_mul, div_mul_cancel₀ _ hv.ne',
    mul_comm (volume.real s)]
  refine herr.trans ?_
  rw [mul_right_comm C]
  exact mul_le_mul ht (by linarith) ha (by positivity)

end PrimeFactors
