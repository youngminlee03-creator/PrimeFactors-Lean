import PrimeFactors.IdealLog

/-!
# Finite cubes in the ring of integers

A cube with integral coordinates and side length T has exactly T^d points.
If every class modulo an ideal has a representative with coordinates bounded
by U, translating by these representatives compares ideal counts with the
sizes of two cubes of side lengths T ± 2U.
-/

noncomputable section
namespace PrimeFactors
namespace NormCube

open NumberField Ideal Finset Module
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

abbrev Ix (K : Type) [Field K] [NumberField K] := Free.ChooseBasisIndex ℤ (𝓞 K)

def basis (K : Type) [Field K] [NumberField K] : Basis (Ix K) ℤ (𝓞 K) :=
  Free.chooseBasis ℤ (𝓞 K)

def coord (K : Type) [Field K] [NumberField K] : (𝓞 K) ≃ₗ[ℤ] (Ix K → ℤ) :=
  (basis K).equivFun

theorem expansion (x : 𝓞 K) : ∑ i, coord K x i • basis K i = x := by
  rw [coord, Basis.equivFun_apply]
  exact (basis K).sum_repr x

def cube (z : 𝓞 K) (T : ℕ) : Finset (𝓞 K) :=
  univ.image (fun v : Ix K → Fin T => z + (coord K).symm (fun i => ((v i).val : ℤ)))

theorem cube_card (z : 𝓞 K) (T : ℕ) :
    (cube z T).card = T ^ Module.finrank ℚ K := by
  unfold cube
  rw [card_image_of_injective, card_univ, Fintype.card_fun, Fintype.card_fin,
    Module.finrank_eq_card_basis (integralBasis K)]
  intro v w hv
  have h := (coord K).symm.injective (add_left_cancel hv)
  ext i
  exact Int.ofNat_inj.mp (congrFun h i)

theorem mem_cube {z x : 𝓞 K} {T : ℕ} :
    x ∈ cube z T ↔ ∀ i, 0 ≤ coord K (x-z) i ∧ coord K (x-z) i < T := by
  constructor
  · intro hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    rw [add_sub_cancel_left, LinearEquiv.apply_symm_apply]
    exact fun i => ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (v i).isLt⟩
  · intro hx
    let v : Ix K → Fin T := fun i =>
      ⟨(coord K (x-z) i).toNat, (Int.toNat_lt (hx i).1).mpr (hx i).2⟩
    refine mem_image.mpr ⟨v, mem_univ _, ?_⟩
    have h : (fun i => ((v i).val : ℤ)) = coord K (x-z) :=
      funext fun i => Int.toNat_of_nonneg (hx i).1
    rw [h, LinearEquiv.symm_apply_apply, add_sub_cancel]

theorem card_quot (J : Ideal (𝓞 K)) : Nat.card (𝓞 K ⧸ J) = absNorm J := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]


theorem count {U : ℕ} {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥)
    (r : 𝓞 K ⧸ J → 𝓞 K) (hr : ∀ q, Ideal.Quotient.mk J (r q) = q)
    (hU : ∀ q i, |coord K (r q) i| ≤ U) (z : 𝓞 K) (T : ℕ) :
    (T - 2 * U) ^ Module.finrank ℚ K ≤ ((cube z T).filter fun x => x ∈ J).card * absNorm J ∧
    ((cube z T).filter fun x => x ∈ J).card * absNorm J ≤ (T + 2 * U) ^ Module.finrank ℚ K := by
  haveI := (absNorm_ne_zero_iff J).mp (mt absNorm_eq_zero_iff.mp hJ)
  let S := (cube z T).filter fun x => x ∈ J
  let v := (coord K).symm (fun _ => (U : ℤ))
  have hv : ∀ i, coord K v i = U := by simp [v]
  have hS : Nat.card (↥S × (𝓞 K ⧸ J)) = S.card * absNorm J := by
    rw [Nat.card_prod, card_quot J, Nat.card_eq_fintype_card, Fintype.card_coe]
  change _ ≤ S.card * _ ∧ S.card * _ ≤ _
  rw [← hS]
  constructor
  · let A := cube (z + v) (T - 2 * U)
    let f : 𝓞 K → 𝓞 K := fun x => x - r (Ideal.Quotient.mk J x)
    have hmem (x : ↥A) : f x ∈ S := by
      refine mem_filter.mpr ⟨mem_cube.mpr ?_, Ideal.Quotient.eq.mp (hr (Ideal.Quotient.mk J x)).symm⟩
      intro i
      have h := mem_cube.mp x.2 i
      have h' := abs_le.mp (hU (Ideal.Quotient.mk J x) i)
      simp only [f, map_sub, map_add, Pi.sub_apply, Pi.add_apply, hv] at h ⊢
      omega
    let g : ↥A → ↥S × (𝓞 K ⧸ J) := fun x => (⟨f x, hmem x⟩, Ideal.Quotient.mk J x)
    have hg : Function.Injective g := by
      intro x y h
      have h₁ : f x = f y := congrArg (fun a => a.1.val) h
      have h₂ : Ideal.Quotient.mk J x = Ideal.Quotient.mk J y := congrArg Prod.snd h
      unfold f at h₁
      rw [h₂] at h₁
      exact Subtype.ext (sub_left_injective h₁)
    rw [← cube_card (z + v)]
    simpa only [Nat.card_eq_fintype_card (α := ↥A), Fintype.card_coe] using
      Nat.card_le_card_of_injective g hg
  · let B := cube (z - v) (T + 2 * U)
    have hmem (x : ↥S) (q : 𝓞 K ⧸ J) : x.val + r q ∈ B := by
      refine mem_cube.mpr fun i => ?_
      have h := mem_cube.mp (mem_filter.mp x.2).1 i
      have h' := abs_le.mp (hU q i)
      simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, hv] at h ⊢
      omega
    let g : ↥S × (𝓞 K ⧸ J) → ↥B := fun x => ⟨x.1.val + r x.2, hmem x.1 x.2⟩
    have hg : Function.Injective g := by
      rintro ⟨x,q⟩ ⟨y,s⟩ h
      have he : x.val + r q = y.val + r s := congrArg Subtype.val h
      have hdiff : r q - r s = y.val - x.val := by linear_combination he
      have hqs : q = s := by
        rw [← hr q, ← hr s, Ideal.Quotient.eq, hdiff]
        exact J.sub_mem (mem_filter.mp y.2).2 (mem_filter.mp x.2).2
      subst s
      exact Prod.ext (Subtype.ext (add_right_cancel he)) rfl
    rw [← cube_card (z - v)]
    simpa only [Nat.card_eq_fintype_card (α := ↥B), Fintype.card_coe] using
      Nat.card_le_card_of_injective g hg

end NormCube

end PrimeFactors
