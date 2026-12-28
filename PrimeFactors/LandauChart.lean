import PrimeFactors.LandauBase

/-!
# Smooth parameterizations of the boundary of the fundamental cone

Use a radial parameter in [0,1] instead of its logarithm. This keeps the
parameter domain compact even at the origin. The other coordinates are the
unit lattice coordinates and the arguments at complex places. Each choice of
signs at real places gives a smooth map, and the boundary is contained in
the images of finitely many coordinate faces.
-/

noncomputable section
namespace PrimeFactors
namespace Landau
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.Units dirichletUnitTheorem fundamentalCone Module
open scoped Classical NNReal

variable {K : Type} [Field K] [NumberField K]

abbrev Ix (K : Type) [Field K] := InfinitePlace K ⊕ {w : InfinitePlace K // IsComplex w}
abbrev Signs (K : Type) [Field K] := {w : InfinitePlace K // IsReal w} → Bool

theorem card_Ix (K : Type) [Field K] [NumberField K] :
    Fintype.card (Ix K) = finrank ℚ K := by
  unfold Ix
  rw [Fintype.card_sum, card_eq_nrRealPlaces_add_nrComplexPlaces]
  change nrRealPlaces K + nrComplexPlaces K + nrComplexPlaces K = _
  rw [add_assoc, ← two_mul, card_add_two_mul_card_eq_rank]

def radius (v : realSpace K) : realSpace K :=
  v w₀ • expMapBasis (fun w => if w = w₀ then 0 else v w)

def chart (σ : Signs K) (x : Ix K → ℝ) : euclidean.mixedSpace K :=
  let r := radius (fun w => x (.inl w))
  (euclidean.toMixed K).symm
    ((fun w => if σ w then r w.val else -(r w.val)),
     fun w => (r w.val : ℂ) * Complex.exp ((x (.inr w) : ℂ) * Complex.I))

private theorem radius_smooth (w : InfinitePlace K) :
    ContDiff ℝ 1 (fun v : realSpace K => radius v w) := by
  have hf : ContDiff ℝ 1 (fun v : realSpace K => fun i : InfinitePlace K =>
      if i = w₀ then (0 : ℝ) else v i) := by
    apply contDiff_pi.mpr
    intro i
    by_cases h : i = w₀
    · simp only [if_pos h]
      exact contDiff_const
    · simp only [if_neg h]
      fun_prop
  have hg := (completeBasis K).equivFunL.symm.contDiff.comp hf
  simp only [radius, Pi.smul_apply, smul_eq_mul, expMapBasis_apply, expMap_apply]
  exact (show ContDiff ℝ 1 (fun v : realSpace K => v w₀) by fun_prop).mul
    (contDiff_const.mul (contDiff_pi.mp hg w)).exp

theorem chart_smooth (σ : Signs K) : ContDiff ℝ 1 (chart σ) := by
  have hr (w : InfinitePlace K) :
      ContDiff ℝ 1 (fun x : Ix K → ℝ => radius (fun i => x (.inl i)) w) :=
    (radius_smooth w).comp (f := fun x : Ix K → ℝ => fun i => x (.inl i)) (by fun_prop)
  unfold chart
  apply (euclidean.toMixed K).symm.contDiff.comp
  apply ContDiff.prodMk
  · refine contDiff_pi.mpr fun w => ?_
    cases σ w <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact (hr w.val).neg
    · exact hr w.val
  · refine contDiff_pi.mpr fun w => ?_
    exact (Complex.ofRealCLM.contDiff.comp (hr w.val)).mul
      ((Complex.ofRealCLM.contDiff.comp
        (show ContDiff ℝ 1 (fun x : Ix K → ℝ => x (.inr w)) by fun_prop)).mul
        contDiff_const).cexp

theorem chart_lipschitz (σ : Signs K) :
    ∃ L : ℝ≥0, LipschitzOnWith L (chart σ)
      (Set.Icc (fun _ => (-4:ℝ)) (fun _ => (4:ℝ))) := by
  have h := chart_smooth σ
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (fun _ : Ix K => (-4:ℝ))) (b := fun _ => 4)
    ).exists_bound_of_continuousOn (h.continuous_fderiv le_rfl).continuousOn
  refine ⟨C.toNNReal, Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => h.differentiable le_rfl x) (fun x hx => ?_) (convex_Icc _ _)⟩
  exact NNReal.coe_le_coe.mp ((hC x hx).trans (Real.le_coe_toNNReal _))

private theorem radius_of_compactSet {y : realSpace K} (hy : y ∈ compactSet K) :
    ∃ v : realSpace K, (∀ w, 0 ≤ v w ∧ v w ≤ 1) ∧ radius v = y := by
  obtain ⟨c, hc, _, ⟨u, hu, rfl⟩, rfl⟩ := Set.mem_smul.mp hy
  rw [Set.mem_univ_pi] at hu
  let v : realSpace K := fun w => if w = w₀ then c else u w
  refine ⟨v, ?_, ?_⟩
  · intro w
    by_cases he : w = w₀
    · simpa [v, he] using hc
    · simpa [v, he] using hu w
  · have he : (fun w => if w = w₀ then (0 : ℝ) else v w) = u := by
      ext w
      by_cases hw : w = w₀
      · simpa [hw,eq_comm] using hu w₀
      · simp [v, hw]
    unfold radius
    rw [he, show v w₀ = c from if_pos rfl]

private theorem radius_interior {v : realSpace K} (hv : ∀ w, 0 < v w ∧ v w < 1) :
    radius v ∈ expMapBasis '' interior (paramSet K) := by
  let u : realSpace K := fun w => if w = w₀ then Real.log (v w) else v w
  refine ⟨u, ?_, ?_⟩
  · rw [interior_paramSet, Set.mem_univ_pi]
    intro w
    by_cases he : w = w₀
    · simpa [u,he] using Real.log_neg (hv w₀).1 (hv w₀).2
    · simpa [u,he] using hv w
  · rw [expMapBasis_apply'', show u w₀ = _ from if_pos rfl, Real.exp_log (hv w₀).1]
    unfold radius
    congr 2
    funext w
    by_cases he : w = w₀ <;> simp [u, he]

private theorem boundary_radius {z : mixedSpace K} (hz : z ∈ frontier (normLeOne K)) :
    ∃ v : realSpace K, (∀ w, 0 ≤ v w ∧ v w ≤ 1) ∧ radius v = normAtAllPlaces z ∧
      ∃ w, v w = 0 ∨ v w = 1 := by
  obtain ⟨v, hv, he⟩ := radius_of_compactSet (closure_normLeOne_subset K hz.1)
  refine ⟨v, hv, he, ?_⟩
  by_contra! hn
  have hi : ∀ w, 0 < v w ∧ v w < 1 :=
    fun w => ⟨lt_of_le_of_ne (hv w).1 (hn w).1.symm, lt_of_le_of_ne (hv w).2 (hn w).2⟩
  exact hz.2 (subset_interior_normLeOne K (by
    change normAtAllPlaces z ∈ expMapBasis '' interior (paramSet K)
    rw [← he]
    exact radius_interior hi))

abbrev region (K : Type) [Field K] [NumberField K] : Set (euclidean.mixedSpace K) :=
  (euclidean.toMixed K) ⁻¹' normLeOne K

theorem chart_frontier {z : euclidean.mixedSpace K} (hz : z ∈ frontier (region K)) :
    ∃ (σ : Signs K) (x : Ix K → ℝ), x ∈ Set.Icc (fun _ => (-4:ℝ)) (fun _ => (4:ℝ)) ∧
      chart σ x = z ∧ ∃ i, x i = 0 ∨ x i = 1 := by
  let a := euclidean.toMixed K z
  have ha : a ∈ frontier (normLeOne K) := by
    change z ∈ (euclidean.toMixed K).toHomeomorph ⁻¹' frontier (normLeOne K)
    rw [Homeomorph.preimage_frontier]
    exact hz
  obtain ⟨v,hv,he,w,hw⟩ := boundary_radius ha
  let x : Ix K → ℝ := Sum.elim v (fun i => Complex.arg (a.2 i))
  let σ : Signs K := fun i => decide (0 ≤ a.1 i)
  refine ⟨σ, x, ?_, ?_, .inl w, hw⟩
  · have h (i : Ix K) : -4 ≤ x i ∧ x i ≤ 4 := by
      rcases i with i|i
      · change -4 ≤ v i ∧ v i ≤ 4
        constructor <;> linarith [(hv i).1, (hv i).2]
      · change -4 ≤ Complex.arg (a.2 i) ∧ Complex.arg (a.2 i) ≤ 4
        constructor <;> linarith [Complex.neg_pi_lt_arg (a.2 i), Complex.arg_le_pi (a.2 i),
          Real.pi_lt_four]
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  · apply (euclidean.toMixed K).injective
    unfold chart
    rw [ContinuousLinearEquiv.apply_symm_apply]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change (if σ i then radius v i.val else -radius v i.val) = a.1 i
      rw [he, normAtAllPlaces_apply, normAtPlace_apply_of_isReal i.prop, Real.norm_eq_abs]
      by_cases hi : 0 ≤ a.1 i
      · simp [σ, hi, abs_of_nonneg hi]
      · simp [σ, hi, abs_of_neg (lt_of_not_ge hi)]
    · change (radius v i.val : ℂ) * Complex.exp ((Complex.arg (a.2 i) : ℂ) * Complex.I) = a.2 i
      rw [he, normAtAllPlaces_apply, normAtPlace_apply_of_isComplex i.prop]
      exact Complex.norm_mul_exp_arg_mul_I _

end Landau
end PrimeFactors
