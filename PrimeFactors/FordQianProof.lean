import PrimeFactors.IdealContinuation
import PrimeFactors.IdealZF
import PrimeFactors.IdealMangoldt
import PrimeFactors.Perron

/-!
# Ford–Qian, Lemma 2.1, for the polynomial in the paper

The analytic continuation, the zero-free region and the contour
argument are all proved in the imported modules. The sole hypothesis
on the polynomial in the final estimate is irreducibility over ℚ.
-/

noncomputable section
namespace PrimeFactors
open NumberField Filter Real Finset

/-- The prime ideal theorem in the weighted form, with the classical
exponential error term. Constants may depend on the number field. -/
theorem prime_ideal_theorem (K : Type) [Field K] [NumberField K] :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, idealMangoldt K n) - x| ≤ C * x * exp (-a * sqrt (log x)) := by
  obtain ⟨H,a,ha,hol,hg,hone,he⟩ := ideal_continuation K
  obtain ⟨hz,hd⟩ := ideal_ZF (K := K) ha hol hg hone he
  exact Perron.quantitative_pnt hz (idealMangoldt K) (idealMangoldt_nonneg K)
    (fun _ hs => idealMangoldt_summable K hs) hd

/-- The same FordQian predicate used in the proof of §4. -/
theorem ford_qian {F : Polynomial ℤ} (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    FordQian F :=
  idealMangoldt_to_fq hirr prime_ideal_theorem

/-- A version with the error, prime cutoff and root weights expanded. -/
theorem ford_qian_explicit {F : Polynomial ℤ}
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    ∃ b c D : ℝ, 0 < c ∧ 0 < D ∧ ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
      |(∑ p ∈ (range (⌊y⌋₊ + 1)).filter Nat.Prime, (rho F p : ℝ) / p)
        - log (log y) - b| ≤ D * exp (-c * sqrt (log y)) := by
  obtain ⟨b,c,D,hc,hD,h⟩ := ford_qian hirr
  exact ⟨b,c,D,hc,hD,eventually_atTop.mp h⟩

end PrimeFactors
