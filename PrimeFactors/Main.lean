import PrimeFactors.Growth
import PrimeFactors.Pointwise
import PrimeFactors.Ranges

/-!
# Theorem 1.1 from two analytic estimates

This module proves the implication from PairMean and SmallPrimeMean.
Unconditional.lean supplies both estimates for the irreducible polynomials
in the statement, including the constants.
-/

noncomputable section
namespace PrimeFactors
open Filter Topology Finset
open scoped Classical

def value (F : Polynomial ℤ) (n : ℕ) : ℕ := (F.eval (n : ℤ)).natAbs

/-- Proposition 2.1, divided by X. The indexing is by pairs (p,Q), with
the factors of Q unordered. See admissible and mem_pairs in Ranges.lean. -/
def PairMean (F : Polynomial ℤ) (d : ℕ) : Prop :=
  Tendsto (fun X : ℝ =>
    (∑ n ∈ window X, ((pairs d X (value F n)).card : ℝ)) / X)
    atTop (𝓝 (meanCoeff d))

/-- The consequence of the small-prime logarithmic sum estimate used in §4.
It suffices here to have an error o(X log X). -/
def SmallPrimeMean (F : Polynomial ℤ) : Prop :=
  ∀ C : ℝ, 1 < C →
    Tendsto (fun X : ℝ =>
      (∑ n ∈ window X, small (value F n) (C * X)) / (X * Real.log X))
      atTop (𝓝 1)

/-- Conclusion of Theorem 1.1 for a given polynomial. -/
def PositiveProportion (F : Polynomial ℤ) (d : ℕ) : Prop :=
  ∀ᶠ X : ℝ in atTop, proportion d * X ≤
    (((window X).filter (fun n => Good (epsilon d) n (value F n))).card : ℝ)

/-- Theorem 1.1, proved as main_unconditional in Unconditional.lean. -/
def MainStatement : Prop :=
  ∀ (d : ℕ) (F : Polynomial ℤ), 2 ≤ d → F.natDegree = d →
    Irreducible (F.map (Int.castRingHom ℚ)) → PositiveProportion F d

def weight (d : ℕ) (X : ℝ) (m : ℕ) : ℝ := ((pairs d X m).card : ℝ) / cap d

theorem weight_limit {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d) (hmean : PairMean F d) :
    Tendsto (fun X : ℝ => (∑ n ∈ window X, weight d X (value F n)) / X)
      atTop (𝓝 (8 * tau d)) := by
  unfold PairMean at hmean
  have h := hmean.div_const (cap d)
  rw [meanCoeff_eq hd] at h
  refine h.congr' (Eventually.of_forall fun X => ?_)
  simp only [weight, div_eq_mul_inv, ← sum_mul]
  ring

theorem hit_lower {d m : ℕ} {X C : ℝ} (hd : 2 ≤ d) (hx : 1 < X) (hC : 1 < C)
    (hcut : Real.log C ≤ delta d * Real.log X)
    (hm : 0 < m) (hpos : 0 < weight d X m) :
    Real.log (C * X) ≤ small m (C * X) := by
  have hx0 := zero_lt_one.trans hx
  have hc0 := zero_lt_one.trans hC
  have ha : (pairs d X m).Nonempty := by
    apply card_pos.mp
    by_contra h
    have hz := Nat.eq_zero_of_not_pos h
    simp [weight, hz] at hpos
  obtain ⟨s, hs, hp, hlog⟩ := pairs_support hd hx hm ha
  have hcx := le_mul_of_one_le_left hx0.le hC.le
  refine le_trans ?_ (small_ge_sum hs fun p hu => (hp p hu).trans hcx)
  rw [Real.log_mul hc0.ne' hx0.ne']
  linarith

/-- The §4 implication for a single F. Irreducibility is needed upstream
for the analytic inputs, not in the deduction from them. -/
theorem main_of_means {d : ℕ} {F : Polynomial ℤ} (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hpairs : PairMean F d) (hsmall : SmallPrimeMean F) : PositiveProportion F d := by
  obtain ⟨C, hC, hg⟩ := polynomial_growth F d hd hdeg
  apply density_of_means (fun n => Good (epsilon d) n (value F n))
    (fun X n => weight d X (value F n)) (fun X n => small (value F n) (C * X))
    (tau d) (loss d C) (tau_pos hd) (weight_limit hd hpairs) (hsmall C hC)
  have hcut := Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (Real.log C / delta d))
  filter_upwards [hg, hcut, eventually_gt_atTop (1 : ℝ)] with X hgr hlog hx
  intro n hn
  obtain ⟨h₁, h₂⟩ := (mem_window (zero_lt_one.trans hx).le n).mp hn
  obtain ⟨hm, hbound, hlo, hhi⟩ := hgr n h₁ h₂
  apply pointwise hd hC hx h₁ h₂ hm hlo hhi
  · exact div_nonneg (Nat.cast_nonneg _) (cap_pos d).le
  · exact (div_le_one (cap_pos d)).mpr (pairs_card hd hx hm hbound)
  · apply hit_lower hd hx hC _ hm
    rw [mul_comm]
    exact (div_le_iff₀ (delta_pos d)).mp hlog

/-- The two remaining general analytic inputs are explicit arguments. -/
theorem main_reduction
    (hpairs : ∀ (d : ℕ) (F : Polynomial ℤ), 2 ≤ d → F.natDegree = d →
      Irreducible (F.map (Int.castRingHom ℚ)) → PairMean F d)
    (hsmall : ∀ (d : ℕ) (F : Polynomial ℤ), 2 ≤ d → F.natDegree = d →
      Irreducible (F.map (Int.castRingHom ℚ)) → SmallPrimeMean F) :
    MainStatement := by
  intro d F hd hdeg hirr
  exact main_of_means hd hdeg (hpairs d F hd hdeg hirr) (hsmall d F hd hdeg hirr)

end PrimeFactors
