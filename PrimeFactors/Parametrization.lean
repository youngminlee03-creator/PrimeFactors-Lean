import PrimeFactors.CramerBound
import PrimeFactors.ShortVector

/-!
# Short norm parametrization

Lemma 3.1 for a primitive algebraic integer θ. The root r in this
formulation is a root of its monic minimal polynomial. For a nonmonic
input polynomial F the required r is the original root multiplied by
the leading coefficient of F.
-/

noncomputable section
namespace PrimeFactors
open Polynomial NumberField

variable {K : Type} [Field K] [NumberField K]

/-- Data in the short norm parametrization. The definitions of the
denominator and polynomial use only θ and the polynomial representing u. -/
structure ShortParameters (θ : 𝓞 K) (d : ℕ) (B : ℝ) (p : ℕ) (r : ℤ) (c M : ℝ)
    (t j : ℤ) (U : ℤ[X]) : Prop where
  zero_coeff : U.coeff 0 = 0
  degree : U.natDegree < d
  t_bound : |(t : ℝ)| ≤ 2 * B
  coeff_bound : ∀ i, |(U.coeff i : ℝ)| ≤ 2 * B
  short : (p : ℤ) ∣ t + U.eval r
  norm_eq : Algebra.norm ℤ ((t : 𝓞 K) + aeval θ U) = j * p
  j_ne : j ≠ 0
  j_bound : |(j : ℝ)| ≤ c
  primitive : Algebra.adjoin ℚ {((aeval θ U : 𝓞 K) : K)} = ⊤
  denom_pos : 0 < shortDenominator θ U
  g_degree : (shortCramer θ U).natDegree < d
  g_eq : aeval (aeval θ U) (shortCramer θ U) = (shortDenominator θ U : 𝓞 K) * θ
  congruence : (p : ℤ) ∣ (shortCramer θ U).eval (-t) - shortDenominator θ U * r
  size : (shortDenominator θ U : ℝ) + |(((shortCramer θ U).eval (-t) : ℤ) : ℝ)| ≤
    M * B ^ (d.choose 2)

/-- Uniform constants and witnesses in Lemma 3.1. -/
theorem short_parametrization {θ : 𝓞 K} {d : ℕ} (hd : 2 ≤ d)
    (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hdeg : (minpoly ℤ θ).natDegree = d) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧
      ∀ (B : ℝ) (p : ℕ) (r : ℤ), 1 ≤ B → B ^ d ≤ p → (p : ℝ) < 2 * B ^ d →
        c < p → p.Prime → (p : ℤ) ∣ (minpoly ℤ θ).eval r →
        ∃ (t j : ℤ) (U : ℤ[X]), ShortParameters θ d B p r c M t j U := by
  have hrank := (natDegree_minpoly_of_adjoin_eq_top hθ).symm.trans hdeg
  obtain ⟨c, hc, hnorm⟩ := short_polynomial_norm_bound θ hrank
  obtain ⟨M, hM, hsize⟩ := shortCramer_bound θ hdeg
  refine ⟨c, M, hc, hM, ?_⟩
  intro B p r hB hlo hhi hlarge hp hr
  obtain ⟨H, hH, hD, hcoeff, he⟩ := short_polynomial hp hd hB hhi r
  have hbound := (hnorm B H hB hD hcoeff).trans (mul_le_mul_of_nonneg_left hlo hc.le)
  obtain ⟨j, hj, hj0, hjle, hprim⟩ :=
    norm_prime_parameter hp hr he hH (hD.trans_eq hdeg.symm) hbound hlarge
  obtain ⟨t, U, hsplit, hu0, hdu, _, ht, hu, hshort⟩ :=
    split_short_polynomial hH hD hcoeff he
  have heval : aeval θ H = (t : 𝓞 K) + aeval θ U := by
    rw [hsplit, map_add, aeval_C]
    rfl
  have ht0 : H.coeff 0 = t := by rw [hsplit, coeff_add, hu0, add_zero, coeff_C_zero]
  rw [heval, ht0, add_sub_cancel_left] at hprim
  rw [heval] at hj
  exact ⟨t, j, U, hu0, hdu, ht, hu, hshort, hj, hj0, hjle, hprim,
    shortDenominator_pos hθ hprim, (shortCramer_degree θ U).trans_eq hdeg,
    aeval_shortCramer θ U, shortCramer_congruence hr hshort,
    hsize B U t (zero_le_one.trans hB) hdu hu ht⟩

/-- A root of the original polynomial scales to a root of its integral
normalization at every modulus. -/
theorem dvd_integralNormalization_eval {F : ℤ[X]} (hd : 1 ≤ F.natDegree)
    {p r : ℤ} (hr : p ∣ F.eval r) :
    p ∣ F.integralNormalization.eval (F.leadingCoeff * r) := by
  have he := integralNormalization_eval₂_leadingCoeff_mul hd (RingHom.id ℤ) r
  change F.integralNormalization.eval (F.leadingCoeff * r) =
    F.leadingCoeff ^ (F.natDegree - 1) * F.eval r at he
  rw [he]
  exact dvd_mul_of_dvd_right hr _

/-- The root field and the integral generator are fixed once for F.
The reduction statement holds at all moduli, including bad primes. -/
theorem exists_normalized_generator {F : ℤ[X]} {d : ℕ} (hd : 2 ≤ d)
    (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
      Algebra.adjoin ℚ {(θ : K)} = ⊤ ∧ minpoly ℤ θ = F.integralNormalization ∧
      (minpoly ℤ θ).natDegree = d ∧
      ∀ (p : ℕ) (r : ℤ), (p : ℤ) ∣ F.eval r →
        (p : ℤ) ∣ (minpoly ℤ θ).eval (F.leadingCoeff * r) := by
  let f := F.map (Int.castRingHom ℚ)
  letI : Fact (Irreducible f) := ⟨hirr⟩
  let L := AdjoinRoot f
  let x : L := AdjoinRoot.root f
  have hx : aeval x F = 0 := by
    rw [← aeval_map_algebraMap ℚ]
    exact (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
  have hF : F ≠ 0 := fun h => hirr.ne_zero (by rw [h, Polynomial.map_zero])
  have hdim : Module.finrank ℚ L = d := by
    rw [(AdjoinRoot.powerBasis (show f ≠ 0 from hirr.ne_zero)).finrank,
      AdjoinRoot.powerBasis_dim]
    exact (natDegree_map_eq_of_injective Int.cast_injective _).trans hdeg
  let z := algebraMap ℤ L F.leadingCoeff * x
  have hinj : Function.Injective (algebraMap ℤ L) := Int.cast_injective
  have hc := (map_eq_zero_iff (algebraMap ℤ L) hinj).not.mpr (leadingCoeff_ne_zero.mpr hF)
  have hroot : aeval z F.integralNormalization = 0 :=
    integralNormalization_aeval_eq_zero hx fun _ => (map_eq_zero_iff _ hinj).mp
  have hm := monic_integralNormalization hF
  have hint : IsIntegral ℤ z := ⟨_, hm, hroot⟩
  let θ : 𝓞 L := ⟨z, hint⟩
  have hadj : Algebra.adjoin ℚ {(θ : L)} = ⊤ := by
    let A := Algebra.adjoin ℚ {z}
    apply top_unique
    rw [← AdjoinRoot.adjoinRoot_eq_top (f := f), Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    have hz : z ∈ A := Algebra.subset_adjoin (Set.mem_singleton _)
    have hmem := A.mul_mem (A.algebraMap_mem ((algebraMap ℤ ℚ F.leadingCoeff)⁻¹)) hz
    rw [map_inv₀, ← IsScalarTower.algebraMap_apply ℤ ℚ L] at hmem
    change x ∈ A
    exact (inv_mul_cancel_left₀ hc x) ▸ hmem
  have hθdeg := (natDegree_minpoly_of_adjoin_eq_top hadj).trans hdim
  have hmin : minpoly ℤ θ = F.integralNormalization := by
    symm
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic θ.isIntegral) hm
    · rw [← minpoly.algebraMap_eq (IsFractionRing.injective (𝓞 L) L) θ]
      exact minpoly.isIntegrallyClosed_dvd hint hroot
    · rw [hθdeg, natDegree_eq_of_degree_eq integralNormalization_degree, hdeg]
  refine ⟨L, inferInstance, inferInstance, θ, hadj, hmin, hθdeg, ?_⟩
  intro p r hr
  rw [hmin]
  exact dvd_integralNormalization_eval (by omega) hr

/-- Short norm parametrization for every irreducible input polynomial,
with r the original root modulo p. -/
theorem short_parametrization_of_irreducible {F : ℤ[X]} {d : ℕ} (hd : 2 ≤ d)
    (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
      Algebra.adjoin ℚ {(θ : K)} = ⊤ ∧ minpoly ℤ θ = F.integralNormalization ∧
      (minpoly ℤ θ).natDegree = d ∧
      ∃ c M : ℝ, 0 < c ∧ 0 < M ∧
        ∀ (B : ℝ) (p : ℕ) (r : ℤ), 1 ≤ B → B ^ d ≤ p → (p : ℝ) < 2 * B ^ d →
          c < p → p.Prime → (p : ℤ) ∣ F.eval r →
          ∃ (t j : ℤ) (U : ℤ[X]), ShortParameters θ d B p (F.leadingCoeff * r) c M t j U := by
  obtain ⟨L, hL, hnf, θ, hθ, hmin, hθdeg, hroot⟩ :=
    exists_normalized_generator hd hdeg hirr
  obtain ⟨c, M, hc, hM, hpar⟩ := short_parametrization hd hθ hθdeg
  refine ⟨L, hL, hnf, θ, hθ, hmin, hθdeg, c, M, hc, hM, ?_⟩
  intro B p r hB hlo hhi hlarge hp hr
  exact hpar B p _ hB hlo hhi hlarge hp (hroot p r hr)

end PrimeFactors
