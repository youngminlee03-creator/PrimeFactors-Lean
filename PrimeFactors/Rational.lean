import PrimeFactors.Weil
import PrimeFactors.Fractions
import PrimeFactors.Numerator

/-! Local factors in Lemma 3.3.
The finite root set and the interpolation identity are inputs.
The numerator degree, pole cancellation and all translated sums
are derived from them, conditional on SimplePoleWeil. -/

noncomputable section
namespace PrimeFactors
open Real Finset Polynomial

variable {K : Type} [Field K] [DecidableEq K]

def rationalWave (χ : K → ℂ) (E : Finset K) (N : Polynomial K) (t : ℤ) : ℂ :=
  if (t : K) ∈ E then 0 else χ (N.eval (t : K) / ∏ z ∈ E, ((t : K) - z))

theorem rationalWave_eq (χ : K → ℂ) (E : Finset K) (N : Polynomial K)
    (hN : N.natDegree < E.card) :
    rationalWave χ E N = localWave χ E (residueCoeff E N) := by
  funext t
  by_cases ht : (t : K) ∈ E
  · simp [rationalWave, localWave, ht]
  · simp only [rationalWave, localWave, if_neg ht, poleSum, partial_fractions_coeff E N hN ht]

/-- Algebraic hypotheses on a split denominator in characteristic p.
Here z₀ is the distinguished root called θ₁ in the paper. -/
def SplitFactor (p d : ℕ) (W : ℤ → ℂ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : CharP L p) (_ : DecidableEq L)
    (χ : L → ℂ) (R : Finset L) (z₀ c D : L) (u : L → L) (g : Polynomial L),
    PrimeCharacter χ ∧ R.card = d ∧ z₀ ∈ R ∧ g.natDegree < R.card ∧
    D ≠ 0 ∧ c ≠ 0 ∧ (∀ z ∈ R, g.eval (u z) = D * z) ∧
    (∀ z ∈ R, z ^ p ∈ R) ∧ (∀ z ∈ R, u (z ^ p) = u z ^ p) ∧
    z₀ ^ p = z₀ ∧ c ^ p = c ∧ D ^ p = D ∧
    W = rationalWave χ (R.image (fun z => -u z)) (C c * (C (D * z₀) - g.comp (-X)))

variable {p d : ℕ} {W : ℤ → ℂ}

theorem splitFactor_bounds (h : SplitFactor p d W) :
    (∀ t, ‖W t‖ ≤ 1) ∧ Function.Periodic W (p : ℤ) := by
  obtain ⟨L,_,_,_,χ,R,z₀,c,D,u,g,hχ,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := h
  constructor
  · intro t
    unfold rationalWave
    split <;> simp [hχ.norm]
  · intro t
    simp only [rationalWave, Int.cast_add, Int.cast_natCast, CharP.cast_eq_zero L p, add_zero]

theorem lemma33_of_weil (bw : SimplePoleWeil) (hp : p.Prime) (hd : 2 ≤ d)
    (h : SplitFactor p d W) {H : ℕ} {qs : List ℕ}
    (hh : H < p) (hq : ∀ q ∈ qs, q.Prime ∧ p ≠ q)
    (hsize : (d - 1) * 2 ^ qs.length < p) (vs : List ℤ) (hv : ValidShifts H qs vs) :
    ‖∑ i ∈ range p, iterDiff vs W (i : ℤ)‖ ≤
      (2 * ((d : ℝ) - 1) * 2 ^ qs.length - 2) * sqrt p + 1 + d * (2 : ℝ) ^ qs.length := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨L,_,_,_,χ,R,z₀,c,D,u,g,hχ,hcard,hz,hdeg,hD,hc,hu,hR,hup,hzp,hcp,hDp,rfl⟩ := h
  let E := R.image (fun z => -u z)
  let N := C c * (C (D*z₀) - g.comp (-X))
  obtain ⟨hE,he,hN,hn⟩ := lemma33_numerator hz hdeg hD hc hu
  have hneg (z : L) : (-u z) ^ p = -(u z ^ p) := map_neg (frobenius L p) _
  have hEp : ∀ x ∈ E, x ^ p ∈ E := by
    intro x hx
    obtain ⟨z, hz', rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨z ^ p, hR z hz', by rw [hup z hz', hneg]⟩
  have hNp : ∀ x ∈ E, N.eval (x^p) = N.eval x ^ p := by
    intro x hx
    obtain ⟨z, hz', rfl⟩ := mem_image.mp hx
    rw [hneg, ← hup z hz']
    simp only [N, eval_mul, eval_C, eval_sub, eval_comp, eval_neg, eval_X, neg_neg,
      hu z hz', hu _ (hR z hz'), mul_pow, sub_pow_char, hcp, hDp, hzp]
  have hlen := List.Forall₂.length_eq hv
  rw [hlen] at hsize ⊢
  rw [rationalWave_eq χ E N hN]
  exact complete_of_simple_poles bw hd hχ (hE.trans hcard) (erase_subset _ _)
    (residueCoeff_support hn) (by rw [card_erase_of_mem he, hE, hcard])
    (residueCoeff_frobenius hEp hNp) vs (valid_shifts_nonzero hh hq hv) hsize

end PrimeFactors
