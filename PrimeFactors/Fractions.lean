import Mathlib.Algebra.CharP.Reduced
import Mathlib.LinearAlgebra.Lagrange
import PrimeFactors.Poles

/-!
# Simple partial fractions in Lemma 3.3

For a finite set E of distinct denominator roots, the coefficients are
zero outside E and at any root cancelled by the numerator. Frobenius
permutes E when it preserves E, so these coefficients transform with it.
-/

noncomputable section
namespace PrimeFactors
open Finset Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- Coefficient of the reciprocal of X-z, extended by zero outside E. -/
def residueCoeff (E : Finset K) (N : Polynomial K) (z : K) : K :=
  if z ∈ E then N.eval z / ∏ w ∈ E.erase z, (z - w) else 0

/-- At a simple root, all the other linear factors are nonzero. -/
theorem residue_den_ne_zero {E : Finset K} {z : K} (hz : z ∈ E) :
    (∏ w ∈ E.erase z, (z - w)) ≠ 0 := by
  have h := Lagrange.nodalWeight_ne_zero (Set.injOn_id _) hz
  simp only [Lagrange.nodalWeight, id_eq, prod_inv_distrib] at h
  exact fun he => h (by rw [he, inv_zero])

/-- This denominator is the derivative of the monic vanishing polynomial at z. -/
theorem residue_den_eq_derivative {E : Finset K} {z : K} (hz : z ∈ E) :
    (∏ w ∈ E.erase z, (z - w)) = (derivative (Lagrange.nodal E id)).eval z := by
  simpa only [id_eq, Lagrange.eval_nodal] using
    (Lagrange.eval_nodal_derivative_eval_node_eq (v := id) hz).symm

/-- Evaluate the barycentric interpolation formula away from the original roots. -/
theorem simple_partial_fractions (E : Finset K) (N : Polynomial K) {x : K}
    (hN : N.natDegree < E.card) (hx : x ∉ E) :
    N.eval x / (∏ z ∈ E, (x - z)) =
      ∑ z ∈ E, (N.eval z / (∏ w ∈ E.erase z, (z - w))) / (x - z) := by
  have hd : N.degree < (E.card : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hN)
  have hne : ∀ z ∈ E, x ≠ id z := fun z hz he => hx (he.symm ▸ hz)
  have hi := Lagrange.eq_interpolate (Set.injOn_id _) hd
  have heval := congrArg (fun f : Polynomial K => f.eval x) hi
  dsimp only at heval
  rw [Lagrange.eval_interpolate_not_at_node _ hne] at heval
  have hden := Lagrange.eval_nodal_not_at_node hne
  simp only [Lagrange.eval_nodal, id_eq] at heval hden
  rw [heval, mul_div_cancel_left₀ _ hden]
  refine sum_congr rfl fun z _ => ?_
  simp only [Lagrange.nodalWeight, id_eq, prod_inv_distrib, div_eq_mul_inv]
  ac_rfl

/-- The same expression with the coefficients extended by zero. -/
theorem partial_fractions_coeff (E : Finset K) (N : Polynomial K) {x : K}
    (hN : N.natDegree < E.card) (hx : x ∉ E) :
    N.eval x / (∏ z ∈ E, (x - z)) = ∑ z ∈ E, residueCoeff E N z / (x - z) := by
  rw [simple_partial_fractions E N hN hx]
  exact sum_congr rfl fun z hz => by rw [residueCoeff, if_pos hz]

/-- Exactly one numerator zero among the denominator roots leaves
the other roots as the support of the coefficient function. -/
theorem residueCoeff_support {E : Finset K} {N : Polynomial K} {z₀ : K}
    (hN : ∀ z ∈ E, N.eval z = 0 ↔ z = z₀) :
    IsPoleSupport (residueCoeff E N) (E.erase z₀) := by
  intro z
  rw [mem_erase, residueCoeff]
  by_cases hz : z ∈ E
  · rw [if_pos hz]
    refine ⟨fun h => div_ne_zero (mt (hN z hz).mp h.1) (residue_den_ne_zero hz), ?_⟩
    intro h
    exact ⟨fun heq => h (by rw [(hN z hz).mpr heq, zero_div]), hz⟩
  · simp [hz]

/-- Frobenius stability of the coefficient function follows from stability
of the roots and compatibility of the numerator at those roots. -/
theorem residueCoeff_frobenius {p : ℕ} [Fact p.Prime] [CharP K p]
    {E : Finset K} {N : Polynomial K}
    (hE : ∀ z ∈ E, z ^ p ∈ E) (hN : ∀ z ∈ E, N.eval (z ^ p) = N.eval z ^ p) (z : K) :
    residueCoeff E N (z ^ p) = residueCoeff E N z ^ p := by
  let σ := frobenius K p
  have hinj : Function.Injective σ := frobenius_inj K p
  have hperm : E.image σ = E := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injective E hinj).symm.le
    intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    exact hE w hw
  have hmem : σ z ∈ E ↔ z ∈ E := by
    constructor
    · intro hz
      rw [← hperm] at hz
      obtain ⟨w, hw, heq⟩ := mem_image.mp hz
      exact hinj heq ▸ hw
    · exact hE z
  have herase : (E.erase z).image σ = E.erase (σ z) := by
    rw [image_erase hinj, hperm]
  change residueCoeff E N (σ z) = σ (residueCoeff E N z)
  rw [residueCoeff, residueCoeff]
  by_cases hz : z ∈ E
  · have hev : N.eval (σ z) = σ (N.eval z) := hN z hz
    rw [if_pos (hmem.mpr hz), if_pos hz, hev, ← herase, prod_image hinj.injOn,
      map_div₀, map_prod]
    simp only [map_sub]
  · rw [if_neg (mt hmem.mp hz), if_neg hz, map_zero]

end PrimeFactors
end
