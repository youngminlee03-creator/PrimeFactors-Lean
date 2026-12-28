import PrimeFactors.Mass
import PrimeFactors.Rational
import PrimeFactors.ScalarMass

/-! A bound on the number of exceptional scalars, simultaneously for every
possible length of the list of other prime factors. -/

noncomputable section
namespace PrimeFactors
open Finset Real
open scoped Classical

def scalarCoeff (d : ℕ) : ℝ :=
  ((2 * (d * (d - 1)) + 4 : ℕ) : ℝ) *
    (((d - 1) * 2 ^ (2 * (d * (d - 1)) + 3) : ℕ) : ℝ)

theorem scalarCoeff_nonneg (d : ℕ) : 0 ≤ scalarCoeff d := by
  unfold scalarCoeff
  positivity

def ScalarEstimate (d : ℕ) : Prop :=
  ∀ {p : ℕ} {W : ℤ → ℂ}, p.Prime → (d-1) * 2^(2*(d*(d-1))+3) < p →
    SplitFactor p d W → ∀ k : ℕ, k ≤ 2*(d*(d-1))+3 →
    (∑ a ∈ Ico 1 p, shiftMass p k (fun t => W t ^ a)) ≤
      (((d-1) * 2^(2*(d*(d-1))+3) : ℕ) : ℝ) * (p : ℝ)^k * (p : ℝ) ^ (1.5 : ℝ)

theorem bad_scalar_count {p d : ℕ} {W : ℤ → ℂ} (he : ScalarEstimate d) (hp : p.Prime)
    (hlarge : (d-1) * 2^(2*(d*(d-1))+3) < p) (hw : SplitFactor p d W) :
    (((Ico 1 p).filter fun a : ℕ => ¬ lightWave d p (fun t => W t ^ a)).card : ℝ) ≤
      scalarCoeff d * (p:ℝ) ^ (0.75:ℝ) := by
  let n := 2*(d*(d-1))+3
  let f (k a : ℕ) := shiftMass p k (fun t => W t ^ a)
  let lim (k : ℕ) := (p : ℝ)^k * (p : ℝ) ^ (0.75 : ℝ)
  let E (k : ℕ) := (Ico 1 p).filter fun a => lim k < f k a
  let D : ℝ := (((d - 1) * 2 ^ n : ℕ) : ℝ)
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hE (k : ℕ) (hk : k ∈ range (n+1)) :
      ((E k).card : ℝ) ≤ D * (p : ℝ) ^ (0.75 : ℝ) := by
    have hlim : 0 < lim k := by unfold lim; positivity
    apply le_of_mul_le_mul_right _ hlim
    calc
      _ = ∑ _a ∈ E k, lim k := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ E k, f k a := sum_le_sum fun _ ha => (mem_filter.mp ha).2.le
      _ ≤ ∑ a ∈ Ico 1 p, f k a :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => shiftMass_nonneg _ _ _)
      _ ≤ D * (p:ℝ)^k * (p:ℝ)^(1.5:ℝ) :=
        he hp hlarge hw k (Nat.le_of_lt_succ (mem_range.mp hk))
      _ = _ := by
        rw [show (1.5:ℝ) = 0.75 + 0.75 by norm_num, rpow_add hp']
        unfold lim
        ring
  have hsub : ((Ico 1 p).filter fun a : ℕ => ¬ lightWave d p (fun t => W t ^ a)) ⊆
      (range (n+1)).biUnion E := by
    intro a ha
    obtain ⟨ha, hn⟩ := mem_filter.mp ha
    unfold lightWave at hn
    push Not at hn
    obtain ⟨k,hk,h⟩ := hn
    exact mem_biUnion.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),mem_filter.mpr ⟨ha,h⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum hE).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_range, ← mul_assoc]
  rfl


theorem scalarEstimate_proved {d : ℕ} (hd : 2 ≤ d) : ScalarEstimate d :=
  fun hp hl hw k hk => scalar_mass_bound hp hd hl hw k hk

end PrimeFactors
