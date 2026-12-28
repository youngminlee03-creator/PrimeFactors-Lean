import PrimeFactors.BWBase
import PrimeFactors.Fractions
import Mathlib.FieldTheory.Perfect

/-!
# Logarithmic derivative expression for the root weight

Partial fractions at the simple roots of B give a sum over the roots of M
with multiplicity. The logarithmic derivative of M evaluates the inner
sum at each root of B. No separability of M is required.
-/

noncomputable section
namespace PrimeFactors
open Polynomial Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {A B M : Polynomial (ZMod p)}
  {χ : BWField p → ℂ}

def bwPoles (B : Polynomial (ZMod p)) : Finset (BWField p) :=
  (B.aroots (BWField p)).toFinset

theorem mem_bwPoles {x : BWField p} (hb : B.Monic) :
    x ∈ bwPoles B ↔ aeval x B = 0 := by
  rw [bwPoles, Multiset.mem_toFinset, mem_aroots, and_iff_right hb.ne_zero]

theorem bwPoles_card (hsq : Squarefree B) : (bwPoles B).card = B.natDegree := by
  have hsep : B.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  rw [bwPoles, aroots_def, Multiset.toFinset_card_of_nodup (nodup_roots hsep.map)]
  exact (natDegree_eq_card_roots (IsAlgClosed.splits_codomain B)).symm

private theorem bwPoles_nodal (hb : B.Monic) (hsq : Squarefree B) :
    Lagrange.nodal (bwPoles B) id = B.map (algebraMap (ZMod p) (BWField p)) := by
  have hsep : B.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  rw [Lagrange.nodal, prod_eq_multiset_prod, bwPoles, aroots_def, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (nodup_roots hsep.map)]
  exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hb.map _)
    (splits_iff_card_roots.mp (IsAlgClosed.splits _))

private theorem bw_partial_fractions (hb : B.Monic) (hsq : Squarefree B)
    (hlt : A.natDegree < B.natDegree) {x : BWField p} (hx : aeval x B ≠ 0) :
    aeval x A / aeval x B =
      ∑ z ∈ bwPoles B, -(aeval z A / aeval z (derivative B)) * (1 / (z - x)) := by
  let j := algebraMap (ZMod p) (BWField p)
  have hdeg : (A.map j).natDegree < (bwPoles B).card := by
    rw [natDegree_map, bwPoles_card hsq]
    exact hlt
  have hx' : x ∉ bwPoles B := mt (mem_bwPoles hb).mp hx
  have hden : (∏ z ∈ bwPoles B, (x-z)) = aeval x B := by
    have he := congrArg (fun P : Polynomial (BWField p) => P.eval x) (bwPoles_nodal hb hsq)
    simpa only [Lagrange.nodal, eval_prod, eval_sub, eval_X, eval_C, id_eq,
      aeval_def, eval_map] using he
  have ha (z : BWField p) : (A.map j).eval z = aeval z A := by rw [eval_map]; rfl
  rw [← hden, ← ha, simple_partial_fractions _ _ hdeg hx']
  refine sum_congr rfl fun z hz => ?_
  rw [residue_den_eq_derivative hz, bwPoles_nodal hb hsq, derivative_map, ha, eval_map,
    aeval_def z (derivative B), show z - x = -(x-z) from (neg_sub _ _).symm,
    div_neg, neg_mul_neg, mul_one_div]

private theorem bw_character_product {K : Type*} [Field K] {ψ : K → ℂ}
    (hψ : PrimeCharacter ψ) (S : Multiset K) (E : Finset K) (w : K → ℂ) (g : K → K → K)
    (hw : ∀ x ∈ S, w x = ψ (∑ z ∈ E, g z x)) :
    (S.map w).prod = ψ (∑ z ∈ E, (S.map (g z)).sum) := by
  induction S using Multiset.induction_on with
  | empty => simp [hψ.zero]
  | @cons x S ih =>
    have hw' : ∀ y ∈ S, w y = ψ (∑ z ∈ E, g z y) :=
      fun y hy => hw y (Multiset.mem_cons_of_mem hy)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, sum_add_distrib,
      hψ.add, hw x (Multiset.mem_cons_self _ _), ih hw']

def bwLogPhase (A B M : Polynomial (ZMod p)) : BWField p :=
  ∑ z ∈ bwPoles B, -(aeval z A / aeval z (derivative B)) *
    (aeval z (derivative M) / aeval z M)

theorem bwWeight_log (hχ : PrimeCharacter χ) (hb : B.Monic) (hsq : Squarefree B)
    (hlt : A.natDegree < B.natDegree)
    (hgood : ∀ z ∈ bwPoles B, aeval z M ≠ 0) :
    bwWeight p (bwRational p χ A B) M = χ (bwLogPhase A B M) := by
  let g := fun z x : BWField p => -(aeval z A / aeval z (derivative B)) * (1 / (z - x))
  have hw (x : BWField p) (hx : x ∈ M.aroots (BWField p)) :
      bwRational p χ A B x = χ (∑ z ∈ bwPoles B, g z x) := by
    have hbx : aeval x B ≠ 0 :=
      fun he => hgood x ((mem_bwPoles hb).mpr he) (mem_aroots.mp hx).2
    rw [bwRational, if_neg hbx, bw_partial_fractions hb hsq hlt hbx]
  rw [bwWeight, bw_character_product hχ _ (bwPoles B) _ g hw, bwLogPhase]
  apply congrArg χ
  refine sum_congr rfl fun z hz => ?_
  have he : (M.map (algebraMap (ZMod p) (BWField p))).eval z ≠ 0 := by
    rw [eval_map]
    exact hgood z hz
  have hlog := eval_derivative_div_eval_of_ne_zero_of_splits (IsAlgClosed.splits _) he
  unfold g
  rw [Multiset.sum_map_mul_left, aroots_def, ← hlog, derivative_map, eval_map, eval_map]
  rfl

theorem bwWeight_bad (χ : BWField p → ℂ) (A : Polynomial (ZMod p))
    (hb : B.Monic) (hm : M ≠ 0) {z : BWField p} (hz : z ∈ bwPoles B) (he : aeval z M = 0) :
    bwWeight p (bwRational p χ A B) M = 0 := by
  apply Multiset.prod_eq_zero
  exact Multiset.mem_map.mpr ⟨z,mem_aroots.mpr ⟨hm,he⟩,if_pos ((mem_bwPoles hb).mp hz)⟩

end PrimeFactors
