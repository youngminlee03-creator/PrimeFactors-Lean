import PrimeFactors.BWStepanov
import PrimeFactors.BWBridge
import PrimeFactors.BWEuler
import PrimeFactors.BWTerminate
import PrimeFactors.PowerBound

/-!
# Bombieri–Weil for the reduced rational functions of Lemma 3.3

The estimates over the tower are proved by Stepanov's method.
The Euler identity, degree bound and zero at 1 for the L-polynomial
give the exact constant in the sum over the prime field.
-/
noncomputable section
namespace PrimeFactors
open Polynomial Finset

theorem bombieri_weil : PolynomialFractionWeil := by
  intro p hp ψ hψ A B hb hsq hcop hlt hd hsmall
  obtain ⟨χ,hχ,hχψ⟩ := bw_extend p ψ hψ
  let w := bwRational p χ A B
  obtain ⟨C,hC,hfib⟩ := BW.trace_bound p A B hb hsq hcop hlt
  have hg := bw_growth p χ hχ A B hb C hC hfib
  obtain ⟨hv,hs⟩ := bw_terminate p χ hχ A B hb hsq hcop hlt hd hsmall
  rw [← bw_sum_one p ψ χ hχψ A B]
  exact power_bound hp.out.two_le hd (bw_initial p w) hv hs (bw_recurrence p w) hg

theorem simplePoleWeil : SimplePoleWeil :=
  simplePoleWeil_of_polynomialFraction bombieri_weil

end PrimeFactors
