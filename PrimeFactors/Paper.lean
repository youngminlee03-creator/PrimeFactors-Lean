import PrimeFactors.FQPath
import PrimeFactors.FordQianProof
import PrimeFactors.Unconditional

/-! The unconditional conclusion with the largest prime factor
and both constants written as in Theorem 1.1. -/
noncomputable section
namespace PrimeFactors
open Filter Finset Real
open scoped Classical

/-- The maximum of the prime divisors of the absolute value.
The empty set has supremum zero. -/
def largestPrime (m : ℤ) : ℕ := m.natAbs.primeFactors.sup id

theorem good_iff_largestPrime {m : ℤ} (hm : 0 < m.natAbs) (n : ℕ) (e : ℝ) :
    Good e n m.natAbs ↔ (n : ℝ) ^ (1 + e) < (largestPrime m : ℝ) := by
  unfold Good largestPrime
  constructor
  · rintro ⟨p,hp,hdiv,hle⟩
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,hdiv,hm.ne'⟩
    exact hle.trans_le (Nat.cast_le.mpr (le_sup (f := id) hmem))
  · intro h
    by_contra hno
    have hs : m.natAbs.primeFactors.sup id ≤ ⌊(n : ℝ) ^ (1 + e)⌋₊ := by
      apply Finset.sup_le_iff.mpr
      intro p hp
      obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
      apply Nat.le_floor
      exact le_of_not_gt fun he => hno ⟨p,hprime,hdiv,he⟩
    exact h.not_ge ((Nat.cast_le.mpr hs).trans (Nat.floor_le (by positivity)))

/-! Convert the counting formulation to the exact displayed conclusion. -/
theorem theorem11_of_proportion {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hc : PositiveProportion F d) :
    let ε : ℝ :=
      1 / (8 * ((d : ℝ) - 1) * (d * (d - 1) + 2).factorial *
        (2 : ℝ) ^ ((d ^ 2 + d + 2) * (d + 1))) *
      log (1 + 1 / (80 * ((d ^ 2 + d + 2 : ℕ) : ℝ) * 4 ^ (d * (d - 1) + 2) + 1)) ^
        (d * (d - 1) + 3)
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      6 * ((d : ℝ) - 1) * ε * X ≤
        (((Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter (fun n : ℕ =>
          (n : ℝ) ^ (1 + ε) < (largestPrime (F.eval (n : ℤ)) : ℝ))).card : ℝ) := by
  obtain ⟨_,_,hg⟩ := polynomial_growth F d hd hdeg
  dsimp only
  apply eventually_atTop.1
  filter_upwards [hc,hg,eventually_ge_atTop (0 : ℝ)] with X hX hgr hx
  have heq : (window X).filter (fun n => Good (epsilon d) n (value F n)) =
      (window X).filter (fun n : ℕ => (n : ℝ) ^ (1 + epsilon d) <
        (largestPrime (F.eval (n : ℤ)) : ℝ)) := by
    refine filter_congr fun n hn => ?_
    obtain ⟨h₁,h₂⟩ := (mem_window hx n).mp hn
    exact good_iff_largestPrime (hgr n h₁ h₂).1 n _
  rw [heq, proportion, tau, ← mul_assoc] at hX
  exact hX

/-- Theorem 1.1 using an elementary estimate for the prime sums. -/
theorem theorem11_elementary {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    let ε : ℝ :=
      1 / (8 * ((d : ℝ) - 1) * (d * (d - 1) + 2).factorial *
        (2 : ℝ) ^ ((d ^ 2 + d + 2) * (d + 1))) *
      log (1 + 1 / (80 * ((d ^ 2 + d + 2 : ℕ) : ℝ) * 4 ^ (d * (d - 1) + 2) + 1)) ^
        (d * (d - 1) + 3)
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      6 * ((d : ℝ) - 1) * ε * X ≤
        (((Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter (fun n : ℕ =>
          (n : ℝ) ^ (1 + ε) < (largestPrime (F.eval (n : ℤ)) : ℝ))).card : ℝ) :=
  theorem11_of_proportion hd hdeg (main_pointwise d F hd hdeg hirr)

/-- Intermediate implication with the input from §4 displayed separately. -/
theorem theorem11_from_ford_qian {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hFQ : FordQian F) :
    let ε : ℝ :=
      1 / (8 * ((d : ℝ) - 1) * (d * (d - 1) + 2).factorial *
        (2 : ℝ) ^ ((d ^ 2 + d + 2) * (d + 1))) *
      log (1 + 1 / (80 * ((d ^ 2 + d + 2 : ℕ) : ℝ) * 4 ^ (d * (d - 1) + 2) + 1)) ^
        (d * (d - 1) + 3)
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      6 * ((d : ℝ) - 1) * ε * X ≤
        (((Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter (fun n : ℕ =>
          (n : ℝ) ^ (1 + ε) < (largestPrime (F.eval (n : ℤ)) : ℝ))).card : ℝ) :=
  theorem11_of_proportion hd hdeg (paper_from_ford_qian hd hdeg hirr hFQ)

/-- Independent alternative using shift averages. -/
theorem theorem11_averaged {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    let ε : ℝ :=
      1 / (8 * ((d : ℝ) - 1) * (d * (d - 1) + 2).factorial *
        (2 : ℝ) ^ ((d ^ 2 + d + 2) * (d + 1))) *
      log (1 + 1 / (80 * ((d ^ 2 + d + 2 : ℕ) : ℝ) * 4 ^ (d * (d - 1) + 2) + 1)) ^
        (d * (d - 1) + 3)
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      6 * ((d : ℝ) - 1) * ε * X ≤
        (((Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter (fun n : ℕ =>
          (n : ℝ) ^ (1 + ε) < (largestPrime (F.eval (n : ℤ)) : ℝ))).card : ℝ) :=
  theorem11_of_proportion hd hdeg (main_unconditional d F hd hdeg hirr)

/-- Theorem 1.1 through the pointwise bounds and the proved exponential error of §4. -/
theorem theorem11 {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    let ε : ℝ :=
      1 / (8 * ((d : ℝ) - 1) * (d * (d - 1) + 2).factorial *
        (2 : ℝ) ^ ((d ^ 2 + d + 2) * (d + 1))) *
      log (1 + 1 / (80 * ((d ^ 2 + d + 2 : ℕ) : ℝ) * 4 ^ (d * (d - 1) + 2) + 1)) ^
        (d * (d - 1) + 3)
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      6 * ((d : ℝ) - 1) * ε * X ≤
        (((Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter (fun n : ℕ =>
          (n : ℝ) ^ (1 + ε) < (largestPrime (F.eval (n : ℤ)) : ℝ))).card : ℝ) :=
  theorem11_from_ford_qian hd hdeg hirr (ford_qian hirr)

end PrimeFactors
