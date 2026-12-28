import PrimeFactors.LocalDiff
import Mathlib.Algebra.CharP.Reduced
import PrimeFactors.Decay

/-! The complete sum in Lemma 3.3, starting from a simple-pole expansion.
The Bombieri–Weil estimate itself is an explicit proposition. -/
noncomputable section
namespace PrimeFactors
open Finset Real
open scoped ComplexConjugate

/-- A character on a splitting field, nontrivial on the prime field. -/
structure PrimeCharacter {K : Type*} [Field K] (χ : K → ℂ) : Prop where
  norm : ∀ x, ‖χ x‖ = 1
  sub : ∀ x y, χ (x-y) = χ x * conj (χ y)
  nontrivial : χ 1 ≠ 1

/-- Bombieri–Weil in the special case needed here. The rational function
is a sum of nonzero simple fractions, regular with value zero at infinity.
Frobenius permutes its poles and takes each residue to its p-th power.
Only the points of the prime field contribute to the sum. -/
def SimplePoleWeil : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [DecidableEq K]
    (χ : K → ℂ), PrimeCharacter χ → ∀ (s : Finset K) (f : K → K),
    IsPoleSupport f s → 1 ≤ s.card → s.card < p → (∀ x, f (x ^ p) = f x ^ p) →
    ‖∑ i ∈ range p, localWave χ s f (i : ℤ)‖ ≤ (2 * (s.card : ℝ) - 2) * sqrt p + 1

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem diff_frobenius (vs : List ℤ) {f : K → K} (hf : ∀ x, f (x ^ p) = f x ^ p) :
    let g := (vs.map (fun v : ℤ => (v : K))).foldl residueDiff f
    ∀ x, g (x ^ p) = g x ^ p := by
  induction vs generalizing f with
  | nil => exact hf
  | cons v vs ih =>
    apply ih (f := residueDiff f (v : K))
    intro x
    have he : (v : K) ^ p = v := by rw [← frobenius_def, map_intCast]
    simp only [residueDiff, sub_pow_char, ← hf, add_pow_char, he]

omit [Fact p.Prime] in
theorem valid_shifts_nonzero {H : ℕ} {qs : List ℕ} {vs : List ℤ}
    (hh : H < p) (hq : ∀ q ∈ qs, q.Prime ∧ p ≠ q) (hv : ValidShifts H qs vs) :
    ∀ v ∈ vs.map (fun v : ℤ => (v : K)), v ≠ 0 := by
  induction hv with
  | nil => simp
  | @cons q v qs vs h hv ih =>
    obtain ⟨a, ha, ha', rfl⟩ := h
    obtain ⟨hq₁,hq₂⟩ := hq q (List.mem_cons_self ..)
    rw [List.map_cons]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simpa only [Int.cast_mul, Int.cast_natCast] using
        prime_shift_ne_zero (K := K) ha (ha'.trans_lt hh) hq₁ hq₂
    · exact ih (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) x hx

theorem complete_of_simple_poles [DecidableEq K] (bw : SimplePoleWeil)
    {d : ℕ} (hd : 2 ≤ d) {χ : K → ℂ} (hχ : PrimeCharacter χ)
    {E s : Finset K} {f : K → K} (hE : E.card = d) (hs : s ⊆ E)
    (hf : IsPoleSupport f s) (hc : s.card = d - 1)
    (hF : ∀ x, f (x ^ p) = f x ^ p)
    (vs : List ℤ) (hvs : ∀ v ∈ vs.map (fun v : ℤ => (v : K)), v ≠ 0)
    (hsize : (d-1) * 2 ^ vs.length < p) :
    ‖∑ i ∈ range p, iterDiff vs (localWave χ E f) (i : ℤ)‖ ≤
      (2 * ((d : ℝ) - 1) * 2 ^ vs.length - 2) * sqrt p + 1 + d * (2 : ℝ) ^ vs.length := by
  have hzero (x : K) (hx : x ∉ E) : f x = 0 :=
    Classical.byContradiction fun h => hx (hs ((hf x).mpr h))
  obtain ⟨e,he,hg,hw⟩ := iterDiff_localWave χ hχ.sub E f hzero vs
  obtain ⟨t,ht,ht₁,ht₂⟩ := lemma33_pole_count (ℓ := p) hd hf hc _ hvs
    (by rwa [List.length_map])
  rw [List.length_map] at ht₂
  have hsub : t ⊆ e := fun x hx => by
    by_contra h
    exact (ht x).mp hx (hg x h)
  have hBW := bw p K χ hχ t _ ht ht₁ (ht₂.trans_lt hsize) (diff_frobenius vs hF)
  rw [hw]
  refine (localWave_remove χ hχ.norm hsub ht).trans (add_le_add (hBW.trans ?_) ?_)
  · have ht' : (t.card : ℝ) ≤ ((d : ℝ)-1) * 2 ^ vs.length := by
      have hh := (Nat.cast_le (α := ℝ)).mpr ht₂
      push_cast [Nat.cast_sub (show 1 ≤ d by omega)] at hh
      exact hh
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)) le_rfl
    linarith
  · rw [hE] at he
    exact_mod_cast he

end PrimeFactors
