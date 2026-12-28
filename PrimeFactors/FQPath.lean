import PrimeFactors.Seven
import PrimeFactors.FordQian
import PrimeFactors.SmallSharp

/-! §4 with the quantitative input made explicit. FordQianProof proves it,
and Paper applies this implication to the proved estimate. -/

noncomputable section
namespace PrimeFactors
open Finset Real Filter Topology

theorem paper_from_ford_qian {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) (hFQ : FordQian F) :
    PositiveProportion F d := by
  obtain ⟨u,hu,h⟩ := seven_lower_of_means hd hdeg
    (proposition21_from_roots hd hdeg hirr (root_estimate_of_fq hFQ))
    (indicator_sharp hd hdeg hirr (weighted_of_fq hFQ))
  have hlim := hu.eventually_const_lt
    (show proportion d < 7 * tau d by unfold proportion; linarith [tau_pos hd])
  filter_upwards [hlim,h,eventually_gt_atTop (0 : ℝ)] with X hX hcount hx
  exact (le_div_iff₀ hx).mp (hX.le.trans hcount)

end PrimeFactors
