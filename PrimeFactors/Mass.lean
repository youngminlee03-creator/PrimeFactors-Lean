import PrimeFactors.Decay

noncomputable section
namespace PrimeFactors
open Finset

/-- Sum of the absolute complete sums over nonzero shift residues. -/
def shiftMass (p : ℕ) : ℕ → (ℤ → ℂ) → ℝ :=
  Nat.rec (motive := fun _ => (ℤ → ℂ) → ℝ)
    (fun W => ‖∑ i ∈ range p, W (i : ℤ)‖)
    (fun _ g W => ∑ a ∈ Ico 1 p, g (mulDiff (a : ℤ) W))

theorem shiftMass_zero (p : ℕ) (W : ℤ → ℂ) :
    shiftMass p 0 W = ‖∑ i ∈ range p, W (i : ℤ)‖ := rfl

theorem shiftMass_succ (p k : ℕ) (W : ℤ → ℂ) :
    shiftMass p (k+1) W = ∑ a ∈ Ico 1 p, shiftMass p k (mulDiff (a : ℤ) W) := rfl

theorem shiftMass_nonneg (p k : ℕ) (W : ℤ → ℂ) : 0 ≤ shiftMass p k W := by
  induction k generalizing W with
  | zero => rw [shiftMass_zero]; positivity
  | succ k ih => rw [shiftMass_succ]; exact sum_nonneg fun _ _ => ih _

def lightWave (d p : ℕ) (W : ℤ → ℂ) : Prop :=
  ∀ k : ℕ, k ≤ 2 * (d * (d - 1)) + 3 →
    shiftMass p k W ≤ (p : ℝ) ^ k * (p : ℝ) ^ (0.75 : ℝ)

end PrimeFactors
