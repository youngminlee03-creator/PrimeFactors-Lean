import PrimeFactors.BWTwist
import PrimeFactors.BWLog

/-!
# Termination and the zero at 1 for the rational additive L-function

Choose H with AH = (deg B)⁻¹ modulo B. Under the twist
M ↦ M − B ((MH) mod B), the logarithmic derivative formula changes
by (deg B)⁻¹ at each pole of B. In total this adds 1 to the phase.
Multiplication by the nontrivial scalar χ(1) forces both vanishing sums.
-/

noncomputable section
namespace PrimeFactors
open Polynomial Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {A B H M : Polynomial (ZMod p)}

private theorem bw_inverse_residue (hcop : IsCoprime A B) (hb : B.Monic) :
    ∃ H : Polynomial (ZMod p), ∀ z ∈ bwPoles B,
      aeval z A * aeval z H = (B.natDegree : BWField p)⁻¹ := by
  obtain ⟨U,V,he⟩ := hcop
  refine ⟨C (B.natDegree : ZMod p)⁻¹ * U,?_⟩
  intro z hz
  have hv := congrArg (aeval z) he
  rw [map_add, map_mul, map_mul, (mem_bwPoles hb).mp hz, mul_zero, add_zero, map_one] at hv
  rw [map_mul, aeval_C, map_inv₀, map_natCast, mul_left_comm, mul_comm (aeval z A), hv, mul_one]

private theorem bwTwist_eval (H M : Polynomial (ZMod p)) {z : BWField p}
    (hz : aeval z B = 0) : aeval z (bwTwist B H M) = aeval z M := by
  rw [bwTwist, map_sub, map_mul, hz, zero_mul, sub_zero]

private theorem bwTwist_deriv (hb : B.Monic) (H M : Polynomial (ZMod p)) {z : BWField p}
    (hz : aeval z B = 0) :
    aeval z (derivative (bwTwist B H M)) =
      aeval z (derivative M) - aeval z (derivative B) * (aeval z M * aeval z H) := by
  rw [bwTwist, map_sub, derivative_mul, map_sub, map_add, map_mul, map_mul, hz, zero_mul,
    add_zero, aeval_modByMonic_eq_self_of_root hb hz, map_mul]

theorem bwLogPhase_twist (hb : B.Monic) (hsq : Squarefree B)
    (hd : 0 < B.natDegree) (hsmall : B.natDegree < p)
    (hH : ∀ z ∈ bwPoles B, aeval z A * aeval z H = (B.natDegree : BWField p)⁻¹)
    (hm : ∀ z ∈ bwPoles B, aeval z M ≠ 0) :
    bwLogPhase A B (bwTwist B H M) = 1 + bwLogPhase A B M := by
  have hd' : (B.natDegree : BWField p) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff (BWField p) p B.natDegree).mp (Nat.not_dvd_of_pos_of_lt hd hsmall)
  have hsum : (∑ _ ∈ bwPoles B, (B.natDegree : BWField p)⁻¹) = 1 := by
    rw [sum_const, nsmul_eq_mul, bwPoles_card hsq, mul_inv_cancel₀ hd']
  have hsep : B.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  unfold bwLogPhase
  rw [← hsum, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have hroot := (mem_bwPoles hb).mp hz
  have hder := hsep.aeval_derivative_ne_zero hroot
  have hM := hm z hz
  rw [bwTwist_eval H M hroot, bwTwist_deriv hb H M hroot, ← hH z hz]
  field_simp
  ring

theorem bw_terminate (p : ℕ) [Fact p.Prime] (χ : BWField p → ℂ) (hχ : PrimeCharacter χ)
    (A B : Polynomial (ZMod p)) (hb : B.Monic) (hsq : Squarefree B)
    (hcop : IsCoprime A B) (hlt : A.natDegree < B.natDegree)
    (hd : 2 ≤ B.natDegree) (hsmall : B.natDegree < p) :
    (∀ n, 2*B.natDegree ≤ n → bwCoeff p (bwRational p χ A B) n = 0) ∧
      ∑ i ∈ Finset.range (2*B.natDegree), bwCoeff p (bwRational p χ A B) i = 0 := by
  obtain ⟨H,hH⟩ := bw_inverse_residue hcop hb
  have hd' : 0 < B.natDegree := by omega
  apply bw_terminate_of_twist hb hd' H hχ.nontrivial
  intro M hm
  by_cases hgood : ∀ z ∈ bwPoles B, aeval z M ≠ 0
  · have hgood' : ∀ z ∈ bwPoles B, aeval z (bwTwist B H M) ≠ 0 := by
      intro z hz
      rw [bwTwist_eval H M ((mem_bwPoles hb).mp hz)]
      exact hgood z hz
    rw [bwWeight_log hχ hb hsq hlt hgood', bwWeight_log hχ hb hsq hlt hgood,
      bwLogPhase_twist hb hsq hd' hsmall hH hgood, hχ.add]
  · push Not at hgood
    obtain ⟨z,hz,he⟩ := hgood
    have he' := (bwTwist_eval H M ((mem_bwPoles hb).mp hz)).trans he
    rw [bwWeight_bad χ A hb hm hz he, bwWeight_bad χ A hb (bwTwist_ne_zero hb H hm) hz he',
      mul_zero]

end PrimeFactors
