/-
Parts of the ideal-class correspondences below are adapted from
Mathlib/NumberTheory/NumberField/Ideal/Asymptotics.lean.
Copyright (c) 2025 Xavier Roblot. Released under the Apache 2.0 license.
-/
import PrimeFactors.LandauChart

/-!
# Ideal classes and dilations of the fundamental region

Multiplication by a representative of the inverse class reduces the count to
principal ideals divisible by that representative. The lattice count includes
one point for each torsion unit.
-/

noncomputable section
namespace PrimeFactors
namespace Landau

open NumberField Ideal Submodule
open NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.Units fundamentalCone
open scoped Classical nonZeroDivisors Pointwise

variable {K : Type} [Field K] [NumberField K]

def classCount (c : ClassGroup (𝓞 K)) (x : ℝ) : ℝ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ x ∧ ClassGroup.mk0 I = c}

abbrev classLattice (J : (Ideal (𝓞 K))⁰) : Submodule ℤ (euclidean.mixedSpace K) :=
  ZLattice.comap ℝ (idealLattice K (FractionalIdeal.mk0 K J)) (euclidean.toMixed K).toLinearMap

variable {C : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰} {s : ℝ}

private theorem principal_count (hJ : ClassGroup.mk0 J = C⁻¹) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ s ∧ ClassGroup.mk0 I = C}
      = Nat.card {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
        absNorm (I : Ideal (𝓞 K)) ≤ s * absNorm (J : Ideal (𝓞 K))} := by
  simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
  refine Nat.card_congr ?_
  refine ((Equiv.dvd J).subtypeEquiv fun I ↦ ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : (Ideal (𝓞 K))⁰ ↦ J ∣ I) _)
  rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
  simp_rw [Equiv.dvd_apply, Submonoid.coe_mul, ← Submonoid.mul_def, _root_.map_mul, hJ,
    inv_mul_eq_one, Nat.cast_mul, mul_comm s, eq_comm, and_comm, and_congr_left_iff]
  exact fun _ ↦
    (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J))).symm

open Classical in
private def pointEquiv :
    ↑({x | x ∈ (euclidean.toMixed K) ⁻¹' fundamentalCone K ∧ mixedEmbedding.norm ((euclidean.toMixed K) x) ≤ s} ∩
      (ZLattice.comap ℝ (idealLattice K ((FractionalIdeal.mk0 K) J)) (euclidean.toMixed K).toLinearMap))
        ≃ {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ s} := by
  rw [ZLattice.coe_comap]
  refine (((euclidean.toMixed K).toEquiv.image _).trans (Equiv.setCongr ?_)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ (mixedEmbedding.norm · ≤ s)).symm
  ext
  simp_rw [mem_idealSet, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe,
    mem_idealLattice, FractionalIdeal.coe_mk0]
  constructor
  · rintro ⟨_, ⟨⟨hx₁, hx₂⟩, _, ⟨x, hx₃, rfl⟩, rfl⟩, rfl⟩
    exact ⟨⟨hx₁, x, hx₃, rfl⟩, hx₂⟩
  · rintro ⟨⟨hx₁, ⟨x, hx₂, rfl⟩⟩, hx₃⟩
    exact ⟨(euclidean.toMixed K).symm (mixedEmbedding K x), ⟨⟨hx₁, hx₃⟩, ⟨(x : K), by simp [hx₂], rfl⟩⟩, rfl⟩

theorem bounded_region (K : Type) [Field K] [NumberField K] :
    Bornology.IsBounded (region K) := by
  have h := (euclidean.toMixed K).symm.lipschitz.isBounded_image (isBounded_normLeOne K)
  rw [ContinuousLinearEquiv.image_eq_preimage] at h
  exact h

theorem measurable_region (K : Type) [Field K] [NumberField K] : MeasurableSet (region K) :=
  (euclidean.toMixed K).continuous.measurable (measurableSet_normLeOne K)

private theorem dilate (K : Type) [Field K] [NumberField K] {r : ℝ} (hr : 0 < r) :
    r • region K = {x | x ∈ (euclidean.toMixed K) ⁻¹' fundamentalCone K ∧
      mixedEmbedding.norm ((euclidean.toMixed K) x) ≤ r ^ Module.finrank ℚ K} := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', region, Set.mem_preimage, map_smul,
    mem_normLeOne, smul_mem_iff_mem (inv_ne_zero hr.ne'), mixedEmbedding.norm_smul,
    abs_of_pos (inv_pos.mpr hr), inv_pow, inv_mul_le_iff₀ (pow_pos hr _), mul_one]
  rfl

theorem class_count_eq (hJ : ClassGroup.mk0 J = C⁻¹) {r : ℝ} (hr : 0 < r)
    (hrx : r ^ Module.finrank ℚ K = s * (absNorm J.val : ℝ)) :
    classCount C s * (torsionOrder K : ℝ) =
      (Nat.card ↥((r • region K) ∩ (classLattice J : Set _)) : ℝ) := by
  rw [classCount, ← Nat.cast_mul, principal_count hJ, card_isPrincipal_dvd_norm_le,
    dilate K hr, hrx, classLattice, Nat.card_congr (pointEquiv (J := J) (s := s * absNorm J.val))]

theorem sum_classCount (K : Type) [Field K] [NumberField K] (x : ℝ) :
    idealA K x = ∑ c : ClassGroup (𝓞 K), classCount c x := by
  let A := {I : (Ideal (𝓞 K))⁰ // (absNorm I.1 : ℝ) ≤ x}
  let e : A ≃ ↥(idealBox K x) :=
    { toFun := fun I => ⟨I.1.1, mem_idealBox.mpr
        ⟨mem_nonZeroDivisors_iff_ne_zero.mp I.1.2, I.2⟩⟩
      invFun := fun I => ⟨⟨I.1, mem_nonZeroDivisors_iff_ne_zero.mpr (mem_idealBox.mp I.2).1⟩,
        (mem_idealBox.mp I.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Fintype A := Fintype.ofEquiv _ e.symm
  have hA : idealA K x = (Fintype.card A : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_coe]
    rfl
  let f : A → ClassGroup (𝓞 K) := fun I => ClassGroup.mk0 I.val
  rw [hA, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  let e' := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun I : (Ideal (𝓞 K))⁰ => (absNorm I.1 : ℝ) ≤ x) (fun I => ClassGroup.mk0 I = c)
  rw [classCount, ← Nat.card_congr e', Nat.card_eq_fintype_card]
  congr 1
  exact (Fintype.subtype_card _ (fun I => by simp [f])).symm

end Landau
end PrimeFactors
