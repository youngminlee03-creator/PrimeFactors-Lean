import PrimeFactors.RowChoice
import PrimeFactors.NormSplit
import PrimeFactors.LocalSplit

/-!
# Local factors of the short norm parametrization

Away from a fixed finite set of primes, the splitting and interpolation
properties hold uniformly for every short row. The sign of the leading
coefficient is applied to both the Cramer polynomial and its denominator.
-/

noncomputable section
namespace PrimeFactors
open Filter Polynomial NumberField

theorem short_local {K : Type} [Field K] [NumberField K] {θ : 𝓞 K}
    {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hmin : minpoly ℤ θ = F.integralNormalization)
    (hθdeg : (minpoly ℤ θ).natDegree = d) :
    ∀ᶠ q : ℕ in atTop, q.Prime → ∀ {B c M : ℝ} {p : ℕ} {r t j : ℤ} {U : Polynomial ℤ},
      ShortParameters θ d B p r c M t j U → ∀ (i : RootPair) (h : ℕ),
        i.2 ∈ rootResidues F i.1 → Squarefree i.1 → q ∈ i.1.primeFactors →
        i.1.Coprime (shortRow θ F.leadingCoeff U j).b → ¬ q ∣ h → ¬ (q : ℤ) ∣ j →
        let R := shortRow θ F.leadingCoeff U j
        SplitFactor q d (localV R.b R.j R.m R.G h i q) := by
  filter_upwards [norm_split hθ hθdeg] with q hsplit
  intro hp B c M p r t j U hparam i h hroot hsq hmem hcop hh hj
  letI : Fact q.Prime := ⟨hp⟩
  obtain ⟨L,_,_,_,Z,hcard,_,hroots,hZ,hfields⟩ := hsplit hp
  let a := F.leadingCoeff
  let g := C a.sign * shortCramer θ U
  let D := a.sign * shortDenominator θ U
  let R := shortRow θ a U j
  have hD : (R.b : ℤ) = a * D := row_den_eq hparam.denom_pos
  have hg : g.natDegree < d := (natDegree_C_mul_le _ _).trans_lt hparam.g_degree
  have hrel : aeval (aeval θ U) g = (D : 𝓞 K) * θ := by
    rw [show g = C a.sign * shortCramer θ U from rfl, map_mul, aeval_C, hparam.g_eq,
      show D = a.sign * shortDenominator θ U from rfl, Int.cast_mul, mul_assoc]
    rfl
  obtain ⟨u,_,hu,hup,hm⟩ := hfields U g D hrel
  have hq : q ∣ i.1 := Nat.dvd_of_mem_primeFactors hmem
  have hqi : (q : ℤ) ∣ F.eval (i.2 : ℤ) :=
    (Int.natCast_dvd_natCast.mpr hq).trans (mem_rootResidues.mp hroot).2
  have hminroot : (q : ℤ) ∣ (minpoly ℤ θ).eval (a * (i.2 : ℤ)) := by
    rw [hmin]
    exact dvd_integralNormalization_eval (by omega) hqi
  have hz₀ : (a : L) * (i.2 : L) ∈ Z := by
    simpa only [Int.cast_mul, Int.cast_natCast] using hroots _ hminroot
  have hb : ¬ (q : ℤ) ∣ (R.b : ℤ) :=
    mt Int.natCast_dvd_natCast.mp (hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hq hcop))
  have hq' : ¬ q ∣ i.1 / q :=
    mt (Nat.dvd_div_iff_mul_dvd hq).mp ((Nat.squarefree_iff_prime_squarefree.mp hsq) q hp)
  have hG : R.G = fun t => g.eval (-t) := by
    funext x
    simp only [g, eval_mul, eval_C]
    rfl
  change SplitFactor q d (localV R.b j R.m R.G h i q)
  rw [hG]
  exact splitFactor_localV_of_not_dvd hD hcard hz₀ hg hu hZ hup hm hb hh hj hq'

end PrimeFactors
