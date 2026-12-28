import PrimeFactors.Trig

/-! Discrete Fourier averages for the Erdős–Turán inequality. -/
noncomputable section
namespace PrimeFactors.ET
open Finset Real
open scoped ComplexConjugate

def saw {ι : Type*} (s : Finset ι) (z : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, (Int.fract (t-z i) - 1/2)

def kernel (H L j : ℕ) : ℝ := ‖∑ k ∈ range H, phase ((k : ℝ) * grid L j)‖ ^ 2

def smooth {ι : Type*} (s : Finset ι) (z : ι → ℝ) (H L : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range L, kernel H L j * saw s z (t - grid L j)

def far (H L : ℕ) : Finset ℕ := (range L).filter fun j =>
  16 / (H:ℝ) ≤ grid L j ∧ grid L j ≤ 1 - 16 / (H:ℝ)

theorem ph_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem ph_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  rw [phase, phase, phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
theorem ph_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  rw [phase, phase, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    mul_neg, Complex.ofReal_neg, neg_mul, mul_neg]
theorem ph_int (h : ℤ) : phase (h : ℝ) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I h using 2
  push_cast
  ring

end PrimeFactors.ET
