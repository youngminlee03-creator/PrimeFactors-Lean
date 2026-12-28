import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Analytic hypotheses for the classical zero-free region

For the application H(s) is (s−1)ζ(s). The expression zfLog is therefore
the negative logarithmic derivative of ζ to the right of the line σ=1.
-/

noncomputable section
namespace PrimeFactors

def zfLog (H : ℂ → ℂ) (s : ℂ) : ℂ := 1 / (s-1) - deriv H s / H s

structure ZFInput (H : ℂ → ℂ) (a : ℝ) : Prop where
  ha : 0 < a
  hol : ∀ s : ℂ, 1 - a < s.re → DifferentiableAt ℂ H s
  growth : ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, 1 - a < s.re → s.re ≤ 4 →
    ‖H s‖ ≤ C * (‖s‖ + 2) ^ C
  one : H 1 ≠ 0
  right : ∀ s : ℂ, 1 < s.re → H s ≠ 0
  lower : ∀ σ : ℝ, 1 < σ → ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s.re = σ → c ≤ ‖H s‖
  pos : ∀ σ t : ℝ, 1 < σ → 0 ≤ 3 * (zfLog H σ).re +
    4 * (zfLog H (σ + t * Complex.I)).re + (zfLog H (σ + (2*t : ℝ) * Complex.I)).re

end PrimeFactors
