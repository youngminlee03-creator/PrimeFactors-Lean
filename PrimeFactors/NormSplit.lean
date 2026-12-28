import PrimeFactors.NormPrime
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Factoring integral norms after reduction

We write the matrix of multiplication by P(θ) using integer remainders
modulo the monic minimal polynomial G. When G has a full set of distinct
roots in a field L, their Vandermonde matrix diagonalizes this matrix
over L. The determinant then gives the desired norm factorization.
-/

noncomputable section
namespace PrimeFactors
open Polynomial NumberField Matrix Finset Filter

private def multMatrix (G P : ℤ[X]) (d : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ((P * X ^ (j : ℕ)) %ₘ G).coeff (i : ℕ)

private theorem multMatrix_eval {L : Type} [Field L] {G : ℤ[X]} (hm : G.Monic)
    (h1 : G ≠ 1) {d : ℕ} (hd : G.natDegree = d) (P : ℤ[X]) {z : L}
    (hz : aeval z G = 0) (j : Fin d) :
    ∑ i : Fin d, ((multMatrix G P d i j : ℤ) : L) * z ^ (i : ℕ) =
      aeval z P * z ^ (j : ℕ) := by
  let Q := (P * X ^ (j : ℕ)) %ₘ G
  have hdeg : Q.natDegree < d := (natDegree_modByMonic_lt _ hm h1).trans_eq hd
  have he : aeval z Q = aeval z P * z ^ (j : ℕ) := by
    rw [show Q = _ from modByMonic_eq_sub_mul_div _ hm, map_sub, map_mul, map_mul, hz,
      zero_mul, sub_zero, map_pow, aeval_X]
  rw [← he, aeval_def, eval₂_eq_sum_range' _ hdeg, ← Fin.sum_univ_eq_sum_range]
  rfl

private theorem multMatrix_eq_leftMul {K : Type} [Field K] [NumberField K]
    (b : PowerBasis ℚ K) {G : ℤ[X]} (hm : G.Monic)
    (hd : G.natDegree = b.dim) (hz : aeval b.gen G = 0) (P : ℤ[X]) :
    (Int.castRingHom ℚ).mapMatrix (multMatrix G P b.dim) =
      Algebra.leftMulMatrix b.basis (aeval b.gen P) := by
  have h1 : G ≠ 1 := by
    intro he
    rw [he, map_one] at hz
    exact one_ne_zero hz
  ext i j
  let v : Fin b.dim → ℚ := fun k => (multMatrix G P b.dim k j : ℚ)
  have hv : b.basis.equivFun.symm v = aeval b.gen P * b.basis j := by
    rw [Module.Basis.equivFun_symm_apply, b.basis_eq_pow]
    simp only [v, b.basis_eq_pow, Algebra.smul_def, eq_ratCast, Rat.cast_intCast]
    exact multMatrix_eval hm h1 hd P hz j
  have he := congrArg (fun x => b.basis.equivFun x i) hv
  simp only [LinearEquiv.apply_symm_apply, Module.Basis.equivFun_apply] at he
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  exact he

private theorem multMatrix_det {L : Type} [Field L] {G : ℤ[X]} (hm : G.Monic)
    (h1 : G ≠ 1) {d : ℕ} (hd : G.natDegree = d) (P : ℤ[X]) {R : Finset L}
    (hc : R.card = d) (hr : ∀ z ∈ R, aeval z G = 0) :
    ((multMatrix G P d).det : L) = ∏ z ∈ R, aeval z P := by
  let e := (R.equivFinOfCardEq hc).symm
  let z : Fin d → L := fun i => (e i).val
  have hinj : Function.Injective z := Subtype.val_injective.comp e.injective
  let M := (Int.castRingHom L).mapMatrix (multMatrix G P d)
  have hM : vandermonde z * M =
      diagonal (fun i => aeval (z i) P) * vandermonde z := by
    ext i j
    rw [Matrix.mul_apply, diagonal_mul, vandermonde_apply]
    apply Eq.trans _ (multMatrix_eval hm h1 hd P (hr (z i) (e i).prop) j)
    refine sum_congr rfl fun k _ => mul_comm _ _
  have hdet := congrArg Matrix.det hM
  rw [det_mul, det_mul, det_diagonal, mul_comm] at hdet
  have hprod := mul_right_cancel₀ (det_vandermonde_ne_zero_iff.mpr hinj) hdet
  change (Int.castRingHom L) (multMatrix G P d).det = _
  rw [RingHom.map_det, hprod]
  exact (e.prod_comp (fun x : R => aeval x.val P)).trans
    (Finset.prod_attach R (fun x => aeval x P))

/-- The integral norm can be computed over any field in which the minimal
polynomial has a full set of distinct roots. This holds for all P, without
a primitivity or separability condition on P(θ). -/
theorem norm_aeval_eq_prod {K L : Type} [Field K] [NumberField K] [Field L]
    {θ : 𝓞 K} (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) {R : Finset L}
    (hc : R.card = (minpoly ℤ θ).natDegree)
    (hr : ∀ z ∈ R, aeval z (minpoly ℤ θ) = 0) (P : ℤ[X]) :
    ((Algebra.norm ℤ (aeval θ P) : ℤ) : L) = ∏ z ∈ R, aeval z P := by
  let b := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ (θ : K)) hθ
  let G := minpoly ℤ θ
  have hm : G.Monic := minpoly.monic θ.isIntegral
  have hd : G.natDegree = b.dim := (natDegree_minpoly_of_adjoin_eq_top hθ).trans b.finrank
  let f := IsScalarTower.toAlgHom ℤ (𝓞 K) K
  have hz : aeval b.gen G = 0 := by
    change aeval (f θ) (minpoly ℤ θ) = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have h1 : G ≠ 1 := by
    intro h
    rw [h, map_one] at hz
    exact one_ne_zero hz
  have he : Algebra.norm ℤ (aeval θ P) = (multMatrix G P b.dim).det := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int]
    change Algebra.norm ℚ (f (aeval θ P)) = (Int.castRingHom ℚ) _
    rw [← aeval_algHom_apply, Algebra.norm_eq_matrix_det b.basis, RingHom.map_det,
      multMatrix_eq_leftMul b hm hd hz]
    rfl
  rw [he]
  exact multMatrix_det hm h1 hd P (hc.trans hd) hr

/-- An integral Bézout relation excludes only finitely many characteristics
when reducing the minimal polynomial. -/
theorem eventually_separable_minpoly {K : Type} [Field K] [NumberField K] (θ : 𝓞 K) :
    ∀ᶠ q : ℕ in atTop, ∀ _ : Fact q.Prime,
      ((minpoly ℤ θ).map (Int.castRingHom (ZMod q))).Separable := by
  have hirr : Irreducible ((minpoly ℤ θ).map (Int.castRingHom ℚ)) := by
    have he := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe
    rw [minpoly.algebraMap_eq (A := ℤ) (IsFractionRing.injective (𝓞 K) K)] at he
    change Irreducible ((minpoly ℤ θ).map (algebraMap ℤ ℚ))
    rw [← he]
    exact minpoly.irreducible (IsIntegral.of_finite _ _)
  obtain ⟨m, hm, A, B, hab⟩ := integral_bezout (minpoly ℤ θ) hirr
  filter_upwards [eventually_gt_atTop m.natAbs] with q hq
  intro hprime
  let f := Int.castRingHom (ZMod q)
  have hne : f m ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hm) hq
      (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd m q).mp h))
  have he := congrArg (Polynomial.map f) hab
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at he
  rw [separable_def, derivative_map]
  refine ⟨C (f m)⁻¹ * A.map f, C (f m)⁻¹ * B.map f, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, he, ← map_mul, inv_mul_cancel₀ hne, map_one]

private theorem frobenius_aeval_int {L : Type} [Field L] {q : ℕ} [Fact q.Prime] [CharP L q]
    (z : L) (P : ℤ[X]) :
    aeval (z ^ q) P = (aeval z P) ^ q :=
  aeval_algHom_apply (frobenius L q).toIntAlgHom z P

private theorem transport_aeval_identity {K L : Type} [Field K] [NumberField K] [Field L]
    {θ : 𝓞 K} {z : L} (hz : aeval z (minpoly ℤ θ) = 0) {U g : ℤ[X]} {D : ℤ}
    (h : aeval (aeval θ U) g = (D : 𝓞 K) * θ) :
    aeval (aeval z U) g = (D : L) * z := by
  have he : aeval θ (g.comp U - C D * X) = 0 := by
    rw [map_sub, aeval_comp, map_mul, aeval_C, aeval_X, sub_eq_zero]
    exact h
  obtain ⟨P, hP⟩ := minpoly.isIntegrallyClosed_dvd θ.isIntegral he
  have hzero : aeval z (g.comp U - C D * X) = 0 := by
    rw [hP, map_mul, hz, zero_mul]
  rw [map_sub, aeval_comp, map_mul, aeval_C, aeval_X, sub_eq_zero] at hzero
  exact hzero

/-- The finite splitting field and root set are chosen before U, g and D,
so the exceptional characteristics depend only on θ. -/
theorem norm_split {K : Type} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℕ}
    (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : (minpoly ℤ θ).natDegree = d) :
    ∀ᶠ q : ℕ in atTop, q.Prime →
      ∃ (L : Type) (_ : Field L) (_ : CharP L q) (_ : Finite L) (R : Finset L),
        R.card = d ∧
        (∀ z : L, z ∈ R ↔ ((minpoly ℤ θ).map (Int.castRingHom L)).eval z = 0) ∧
        (∀ r : ℤ, (q : ℤ) ∣ (minpoly ℤ θ).eval r → (r : L) ∈ R) ∧
        (∀ z ∈ R, z ^ q ∈ R) ∧
        ∀ (U g : ℤ[X]) (D : ℤ), aeval (aeval θ U) g = (D : 𝓞 K) * θ →
          ∃ u : L → L, (∀ z : L, u z = (U.map (Int.castRingHom L)).eval z) ∧
            (∀ z ∈ R, (g.map (Int.castRingHom L)).eval (u z) = (D : L) * z) ∧
            (∀ z ∈ R, u (z ^ q) = u z ^ q) ∧
            (∀ t : ℤ, ((Algebra.norm ℤ ((t : 𝓞 K) + aeval θ U) : ℤ) : L) =
              ∏ z ∈ R, ((t : L) + u z)) := by
  filter_upwards [eventually_separable_minpoly θ] with q hsep
  intro hq
  letI : Fact q.Prime := ⟨hq⟩
  let G := minpoly ℤ θ
  let P := G.map (Int.castRingHom (ZMod q))
  let L := P.SplittingField
  let R := (P.rootSet L).toFinset
  have hm : G.Monic := minpoly.monic θ.isIntegral
  have hc : R.card = G.natDegree := by
    unfold R
    rw [Set.toFinset_card,
      card_rootSet_eq_natDegree (hsep inferInstance) (SplittingField.splits P),
      hm.natDegree_map]
  have hmem (z : L) : z ∈ R ↔ aeval z G = 0 := by
    unfold R
    rw [Set.mem_toFinset, mem_rootSet,
      and_iff_right (show P ≠ 0 from map_monic_ne_zero hm)]
    change aeval z (G.map (algebraMap ℤ (ZMod q))) = 0 ↔ _
    rw [aeval_map_algebraMap]
  refine ⟨L, inferInstance, inferInstance, inferInstance, R, hc.trans hd, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [hmem, eval_map]
    rfl
  · intro r hr
    rw [hmem, aeval_def]
    change G.eval₂ (Int.castRingHom L) (Int.castRingHom L r) = 0
    rw [eval₂_at_apply]
    exact (CharP.intCast_eq_zero_iff L q _).mpr hr
  · intro z hz
    rw [hmem, frobenius_aeval_int, (hmem _).mp hz, zero_pow hq.ne_zero]
  intro U g D h
  refine ⟨fun z => aeval z U, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [eval_map]
    rfl
  · intro z hz
    rw [eval_map]
    exact transport_aeval_identity ((hmem _).mp hz) h
  · exact fun z _ => frobenius_aeval_int z U
  · intro t
    have he := norm_aeval_eq_prod hθ hc (fun z hz => (hmem z).mp hz) (C t + U)
    simp only [map_add, aeval_C, algebraMap_int_eq, Int.coe_castRingHom] at he
    exact he

end PrimeFactors
