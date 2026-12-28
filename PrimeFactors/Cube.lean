import PrimeFactors.IdealLog
import PrimeFactors.CubeRep
import PrimeFactors.CubeError
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Translated cubes with comparable norms and uniform ideal counts

Translate a coefficient cube by a large integer multiple of its side length.
At every complex embedding the translation dominates the variation, giving
both a lower and an upper bound for the algebraic norm.
-/

noncomputable section
namespace PrimeFactors
open NumberField Ideal Finset Module Real
open scoped Classical

namespace NormCube

variable {K : Type} [Field K] [NumberField K]

private theorem norm_product (x : 𝓞 K) :
    (absNorm (Ideal.span {x}) : ℝ) = ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (x : K)‖ := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : K)
  rw [← Algebra.coe_norm_int, eq_ratCast, Rat.cast_intCast] at h
  rw [absNorm_span_singleton, Int.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, h, norm_prod]

private def spread (K : Type) [Field K] [NumberField K] : ℝ :=
  ∑ σ : K →ₐ[ℚ] ℂ, ∑ i, ‖σ (basis K i : K)‖

private theorem variation {x z : 𝓞 K} {T : ℕ} (hx : x ∈ cube z T) (σ : K →ₐ[ℚ] ℂ) :
    ‖σ (x : K) - σ (z : K)‖ ≤ (T : ℝ) * spread K := by
  have hσ : ∑ i, ‖σ (basis K i : K)‖ ≤ spread K :=
    single_le_sum (f := fun τ : K →ₐ[ℚ] ℂ => ∑ i, ‖τ (basis K i : K)‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ σ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg _))
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
    ← map_sub, ← map_sub, ← expansion (x-z), map_sum, map_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [zsmul_eq_mul, map_mul, map_mul, map_intCast, map_intCast, norm_mul,
    Complex.norm_intCast, ← RingOfIntegers.coe_eq_algebraMap]
  obtain ⟨hl,hu⟩ := mem_cube.mp hx i
  rw [abs_of_nonneg (Int.cast_nonneg.mpr hl)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu.le) (norm_nonneg _)

private theorem translate_bounds {m T : ℕ} (hm : spread K + 1 ≤ m) {x : 𝓞 K}
    (hx : x ∈ cube ((m*T : ℕ) : 𝓞 K) T) (σ : K →ₐ[ℚ] ℂ) :
    (T : ℝ) ≤ ‖σ (x : K)‖ ∧ ‖σ (x : K)‖ ≤ (2 * (m : ℝ)) * T := by
  let z := σ (((m*T : ℕ) : 𝓞 K) : K)
  have hz : ‖z‖ = (m : ℝ) * T := by
    simp only [z, map_natCast, Complex.norm_natCast]
    rw [Nat.cast_mul]
  have h := variation hx σ
  have h₁ := norm_sub_norm_le z (σ (x : K))
  rw [norm_sub_rev, hz] at h₁
  have h₂ := norm_sub_norm_le (σ (x : K)) z
  rw [hz] at h₂
  have h₃ := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg T : (0 : ℝ) ≤ T)
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) T]

theorem translated (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℕ, ∃ z : 𝓞 K, ∀ x ∈ cube z T,
      (T : ℝ) ^ finrank ℚ K ≤ (absNorm (Ideal.span {x}) : ℝ) ∧
      (absNorm (Ideal.span {x}) : ℝ) ≤ C * T ^ finrank ℚ K := by
  let m := ⌈spread K + 1⌉₊
  have hm : spread K + 1 ≤ m := Nat.le_ceil _
  have hsp : 0 ≤ spread K := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(2 * (m : ℝ)) ^ finrank ℚ K, one_le_pow₀ (by linarith), fun T =>
    ⟨((m*T : ℕ) : 𝓞 K), fun x hx => ?_⟩⟩
  rw [norm_product]
  constructor
  · have h := prod_le_prod (s := univ) (fun _ _ => Nat.cast_nonneg (α := ℝ) T)
      (fun σ _ => (translate_bounds hm hx σ).1)
    rwa [prod_const, card_univ, AlgHom.card] at h
  · have h := prod_le_prod (s := univ) (f := fun σ : K →ₐ[ℚ] ℂ => ‖σ (x : K)‖)
      (fun _ _ => norm_nonneg _) (fun σ _ => (translate_bounds hm hx σ).2)
    rwa [prod_const, card_univ, AlgHom.card, mul_pow] at h

end NormCube

/-- A full cube of algebraic integers whose norms are comparable to the
cardinality of the cube and whose frequency in each ideal approximates
the reciprocal norm with an explicit power-saving error. -/
theorem norm_cube (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ D : ℝ, 1 ≤ D ∧ ∀ T : ℕ, 1 ≤ T → ∃ s : Finset (𝓞 K),
      s.card = T ^ Module.finrank ℚ K ∧
      (∀ x ∈ s, (T : ℝ) ^ Module.finrank ℚ K ≤ (absNorm (Ideal.span {x}) : ℝ) ∧
        (absNorm (Ideal.span {x}) : ℝ) ≤ C * T ^ Module.finrank ℚ K) ∧
      ∀ J : Ideal (𝓞 K), J ≠ ⊥ → (absNorm J : ℝ) ≤ C * T ^ Module.finrank ℚ K →
        |(((s.filter fun x => x ∈ J).card : ℝ) / (T : ℝ) ^ Module.finrank ℚ K) -
          1 / (absNorm J : ℝ)| ≤
            D / T * (absNorm J : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K - 1) := by
  obtain ⟨C, hC, htrans⟩ := NormCube.translated K
  have hB : 1 ≤ (NormCube.mulBound K : ℝ) := by exact_mod_cast NormCube.mulBound_pos K
  obtain ⟨D, hD, herr⟩ := cube_error (Module.finrank_pos : 0 < Module.finrank ℚ K) hB hC
  refine ⟨C, hC, D, hD, fun T hT => ?_⟩
  obtain ⟨z, hz⟩ := htrans T
  refine ⟨NormCube.cube z T, NormCube.cube_card z T, hz, fun J hJ hsize => ?_⟩
  obtain ⟨U, hU, r, hr, hb⟩ := NormCube.representatives hJ
  obtain ⟨hlo, hhi⟩ := NormCube.count hJ r hr hb z T
  have hn := Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.mp hJ)
  exact herr T U _ (absNorm J) hT hn hsize hU hlo hhi

end PrimeFactors
