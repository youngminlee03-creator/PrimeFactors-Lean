import PrimeFactors.IdealBase
import PrimeFactors.RootCounts
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Polynomial.IntegralNormalization

/-!
# Polynomial roots and degree-one prime ideals

The leading coefficient scales a root of a nonmonic polynomial to an integral
generator. Away from that coefficient and the conductor of the resulting
order, Kummer–Dedekind identifies the distinct roots with the primes of
residue degree one.
-/

noncomputable section
namespace PrimeFactors
open Polynomial Finset NumberField RingOfIntegers Filter UniqueFactorizationMonoid

section Roots
variable {p : ℕ} [Fact p.Prime]

private def fieldRoots (F : ℤ[X]) (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.filter fun x => F.eval₂ (Int.castRingHom (ZMod p)) x = 0

private theorem mem_fieldRoots {F : ℤ[X]} {x : ZMod p} :
    x ∈ fieldRoots F p ↔ F.eval₂ (Int.castRingHom (ZMod p)) x = 0 := by
  rw [fieldRoots, mem_filter, and_iff_right (mem_univ x)]

private theorem rho_eq_card_fieldRoots (F : ℤ[X]) (p : ℕ) [Fact p.Prime] :
    rho F p = (fieldRoots F p).card := by
  let f := Int.castRingHom (ZMod p)
  have hcast (n : ℕ) : (n : ZMod p) ∈ fieldRoots F p ↔ (p : ℤ) ∣ F.eval (n : ℤ) := by
    have he : f (n : ℤ) = (n : ZMod p) := map_natCast f n
    rw [mem_fieldRoots, ← he, eval₂_at_apply]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd _ p
  rw [← card_rootResidues]
  refine card_bij' (fun n _ => (n : ZMod p)) (fun x _ => x.val) ?_ ?_ ?_ ?_
  · exact fun n hn => (hcast n).mpr (mem_rootResidues.mp hn).2
  · intro x hx
    refine mem_rootResidues.mpr ⟨x.val_lt, (hcast _).mp ?_⟩
    rwa [ZMod.natCast_zmod_val]
  · exact fun _ hn => ZMod.val_natCast_of_lt (mem_rootResidues.mp hn).1
  · exact fun x _ => ZMod.natCast_zmod_val x

/-- Scaling roots by the leading coefficient preserves their count when
that coefficient is a unit in the residue field. -/
theorem rho_integralNormalization {F : ℤ[X]} (hdeg : 1 ≤ F.natDegree)
    (hl : ¬(p : ℤ) ∣ F.leadingCoeff) :
    rho F p = rho F.integralNormalization p := by
  let f := Int.castRingHom (ZMod p)
  have hc : f F.leadingCoeff ≠ 0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hl
  have hscale (x : ZMod p) :
      f F.leadingCoeff * x ∈ fieldRoots F.integralNormalization p ↔ x ∈ fieldRoots F p := by
    rw [mem_fieldRoots, mem_fieldRoots, integralNormalization_eval₂_leadingCoeff_mul hdeg,
      mul_eq_zero, or_iff_right (pow_ne_zero _ hc)]
  rw [rho_eq_card_fieldRoots, rho_eq_card_fieldRoots]
  refine card_bij (fun x _ => f F.leadingCoeff * x) (fun x => (hscale x).mpr)
    (fun _ _ _ _ => mul_left_cancel₀ hc) ?_
  intro y hy
  refine ⟨y / f F.leadingCoeff, (hscale _).mp ?_, mul_div_cancel₀ _ hc⟩
  rwa [mul_div_cancel₀ _ hc]

variable {K : Type} [Field K]

private theorem rho_minpoly_eq_linearFactors (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] :
    rho (minpoly ℤ θ) p = ((monicFactorsMod θ p).filter (fun Q => Q.natDegree = 1)).card := by
  have hne : (minpoly ℤ θ).map (Int.castRingHom (ZMod p)) ≠ 0 :=
    map_monic_ne_zero (minpoly.monic θ.isIntegral)
  have hlin (x : ZMod p) : X - C x ∈ monicFactorsMod θ p ↔ x ∈ fieldRoots (minpoly ℤ θ) p := by
    rw [monicFactorsMod, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hne,
      and_iff_right (irreducible_X_sub_C _), and_iff_right (monic_X_sub_C _),
      dvd_iff_isRoot, IsRoot.def, eval_map, mem_fieldRoots]
  rw [rho_eq_card_fieldRoots]
  refine card_bij (fun x _ => X - C x) ?_ ?_ ?_
  · exact fun x hx => mem_filter.mpr ⟨(hlin _).mpr hx, natDegree_X_sub_C _⟩
  · exact fun _ _ _ _ he => C_injective (sub_right_inj.mp he)
  · intro Q hQ
    obtain ⟨hQ', hd⟩ := mem_filter.mp hQ
    have hm := ((Polynomial.mem_normalizedFactors_iff hne).mp
      (Multiset.mem_toFinset.mp hQ')).2.1
    have hd' : Q.degree = 1 := by rw [degree_eq_natDegree hm.ne_zero, hd]; rfl
    have he : Q = X - C (-Q.coeff 0) := by
      simpa [hm.leadingCoeff] using eq_X_add_C_of_degree_eq_one hd'
    exact ⟨-Q.coeff 0, (hlin _).mp (he ▸ hQ'), he.symm⟩

variable [NumberField K]

/-- Kummer–Dedekind restricted to monic linear factors, with no multiplicities. -/
theorem rho_minpoly_eq_degreeOne {θ : 𝓞 K} (hp : ¬p ∣ exponent θ) :
    rho (minpoly ℤ θ) p = degreeOne K p := by
  let I := Ideal.span {(p : ℤ)}
  letI : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hi : I ≠ ⊥ := by simp [I, NeZero.ne p]
  have hm (P : Ideal (𝓞 K)) : P ∈ overPrime K p ↔ P ∈ I.primesOver (𝓞 K) := by
    rw [← coe_primesOverFinset hi, mem_coe]
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp
  have hd (Q : {Q // Q ∈ monicFactorsMod θ p}) :
      I.inertiaDeg (e.symm Q).val = Q.val.natDegree :=
    NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hp Q.prop
  rw [rho_minpoly_eq_linearFactors, degreeOne]
  refine card_bij (fun Q hQ => (e.symm ⟨Q, (mem_filter.mp hQ).1⟩).val) ?_ ?_ ?_
  · intro Q hQ
    obtain ⟨hQ', hd'⟩ := mem_filter.mp hQ
    exact mem_filter.mpr ⟨(hm _).mpr (e.symm ⟨Q, hQ'⟩).prop, (hd ⟨Q, hQ'⟩).trans hd'⟩
  · intro Q hQ Q' hQ' he
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext he))
  · intro P hP
    obtain ⟨hP', hd'⟩ := mem_filter.mp hP
    let P' : I.primesOver (𝓞 K) := ⟨P, (hm _).mp hP'⟩
    have hdeg := hd (e P')
    rw [e.symm_apply_apply] at hdeg
    exact ⟨(e P').val, mem_filter.mpr ⟨(e P').prop, hdeg.symm.trans hd'⟩,
      congrArg Subtype.val (e.symm_apply_apply P')⟩

end Roots

section Generator
variable {K : Type} [Field K] [NumberField K]

/-- The integral discriminant of a power basis belongs to the conductor.
Separability ensures it witnesses a nonzero exponent. -/
theorem exponent_ne_zero_of_powerBasis {θ : 𝓞 K} (B : PowerBasis ℚ K)
    (hgen : B.gen = algebraMap (𝓞 K) K θ) : exponent θ ≠ 0 := by
  have hint : IsIntegral ℤ B.gen := hgen.symm ▸ θ.isIntegral_coe
  have hdiscr : IsIntegral ℤ (Algebra.discr ℚ B.basis) :=
    Algebra.discr_isIntegral ℚ fun i => by rw [B.basis_eq_pow]; exact hint.pow _
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp hdiscr
  have hd0 : d ≠ 0 := by
    intro h
    apply Algebra.discr_not_zero_of_basis ℚ B.basis
    rw [← hd, h, map_zero]
  have hdmem : algebraMap ℤ K d ∈ IsLocalization.coeSubmodule K (conductor ℤ θ) := by
    apply mem_coeSubmodule_conductor.mpr
    intro z
    rw [IsScalarTower.algebraMap_apply ℤ ℚ K, hd, ← Algebra.smul_def, ← hgen]
    exact Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := B) hint z.isIntegral_coe
  obtain ⟨y, hy, hy'⟩ := (IsLocalization.mem_coeSubmodule K _).mp hdmem
  rw [IsScalarTower.algebraMap_apply ℤ (𝓞 K) K] at hy'
  have he := IsFractionRing.injective (𝓞 K) K hy'
  rw [exponent, Ne, Ideal.absNorm_eq_zero_iff]
  exact (Submodule.ne_bot_iff _).mpr ⟨d, Ideal.mem_comap.mpr (he ▸ hy), hd0⟩

/-- An integral primitive generator has minimal polynomial of full degree. -/
private theorem minpoly_eq_of_powerBasis {θ : 𝓞 K} (B : PowerBasis ℚ K)
    (hgen : B.gen = algebraMap (𝓞 K) K θ) {G : ℤ[X]}
    (hmon : G.Monic) (hroot : aeval B.gen G = 0) (hd : G.natDegree = Module.finrank ℚ K) :
    minpoly ℤ θ = G := by
  have hint : IsIntegral ℤ B.gen := hgen.symm ▸ θ.isIntegral_coe
  rw [← minpoly.algebraMap_eq (IsFractionRing.injective (𝓞 K) K) θ, ← hgen]
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon
    (minpoly.isIntegrallyClosed_dvd hint hroot)
  rw [hd, B.finrank, ← B.natDegree_minpoly,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, (minpoly.monic hint).natDegree_map]

/-- Multiplying by the nonzero leading coefficient clears denominators without
changing the number field generated by the original root. -/
private theorem exists_integral_generator {F : ℤ[X]} (hF : F ≠ 0) {x : K}
    (hx : aeval x F = 0) (hadj : Algebra.adjoin ℚ {x} = ⊤)
    (hdeg : F.natDegree = Module.finrank ℚ K) :
    ∃ θ : 𝓞 K, minpoly ℤ θ = F.integralNormalization ∧ exponent θ ≠ 0 := by
  let z := algebraMap ℤ K F.leadingCoeff * x
  have inj : Function.Injective (algebraMap ℤ K) := Int.cast_injective
  have hc := (map_eq_zero_iff (algebraMap ℤ K) inj).not.mpr (leadingCoeff_ne_zero.mpr hF)
  have hz : aeval z F.integralNormalization = 0 :=
    integralNormalization_aeval_eq_zero hx fun _ => (map_eq_zero_iff _ inj).mp
  have hint : IsIntegral ℤ z := ⟨_, monic_integralNormalization hF, hz⟩
  have hspan : Algebra.adjoin ℚ {z} = ⊤ := by
    let A := Algebra.adjoin ℚ {z}
    apply top_unique
    rw [← hadj, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    have hzA : z ∈ A := Algebra.subset_adjoin (Set.mem_singleton _)
    have hmem := A.mul_mem (A.algebraMap_mem ((algebraMap ℤ ℚ F.leadingCoeff)⁻¹)) hzA
    rw [map_inv₀, ← IsScalarTower.algebraMap_apply ℤ ℚ K] at hmem
    exact (inv_mul_cancel_left₀ hc x) ▸ hmem
  let B := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) z) hspan
  let θ : 𝓞 K := ⟨z, hint⟩
  have hgen : B.gen = algebraMap (𝓞 K) K θ := rfl
  refine ⟨θ, minpoly_eq_of_powerBasis B hgen (monic_integralNormalization hF) hz ?_,
    exponent_ne_zero_of_powerBasis B hgen⟩
  exact (natDegree_eq_of_degree_eq integralNormalization_degree).trans hdeg

end Generator

/-- The degree-one prime count of the root field agrees with the polynomial
root count outside a finite set of rational primes. -/
theorem exists_degreeOne {F : ℤ[X]} (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      ∀ᶠ p : ℕ in atTop, p.Prime → rho F p = degreeOne K p := by
  let f := F.map (Int.castRingHom ℚ)
  letI : Fact (Irreducible f) := ⟨hirr⟩
  let K := AdjoinRoot f
  have hF : F ≠ 0 := fun h => hirr.ne_zero (by rw [h, Polynomial.map_zero])
  have hx : aeval (AdjoinRoot.root f) F = 0 := by
    rw [← aeval_map_algebraMap ℚ, AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_self
  have hfdeg : f.natDegree = F.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective _
  have hdeg : F.natDegree = Module.finrank ℚ K := by
    rw [(AdjoinRoot.powerBasis (show f ≠ 0 from hirr.ne_zero)).finrank,
      AdjoinRoot.powerBasis_dim, hfdeg]
  obtain ⟨θ, hmin, he⟩ := exists_integral_generator hF hx AdjoinRoot.adjoinRoot_eq_top hdeg
  refine ⟨K, inferInstance, inferInstance, ?_⟩
  filter_upwards [eventually_gt_atTop F.leadingCoeff.natAbs,
    eventually_gt_atTop (exponent θ)] with p hl hp
  intro hprime
  letI : Fact p.Prime := ⟨hprime⟩
  have hpos : 1 ≤ F.natDegree := hfdeg ▸ hirr.natDegree_pos
  have hcoeff : ¬(p : ℤ) ∣ F.leadingCoeff := by
    rw [Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hF)) hl
  rw [rho_integralNormalization hpos hcoeff, ← hmin]
  exact rho_minpoly_eq_degreeOne (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero he) hp)

end PrimeFactors
