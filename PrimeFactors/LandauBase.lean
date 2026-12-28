import PrimeFactors.IdealCount

noncomputable section
namespace PrimeFactors

/-- A uniform metric cover of the boundary by O(r^(n-1)) small balls. -/
def BoundaryCover {E : Type} [MetricSpace E] (s : Set E) (n : ℕ) : Prop :=
  ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ r : ℝ, 1 ≤ r → ∃ t : Finset E,
    (t.card : ℝ) ≤ C * r ^ (n - 1) ∧ ∀ x ∈ frontier s, ∃ y ∈ t, dist x y ≤ M / r

end PrimeFactors
