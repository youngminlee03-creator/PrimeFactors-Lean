import PrimeFactors.BWTrace
import PrimeFactors.BWAux
import PrimeFactors.BWTransfer
import PrimeFactors.BWParameters
import PrimeFactors.BWDistribution
import Mathlib.FieldTheory.Perfect

/-! Counting points on a prescribed trace fibre by Stepanov's method. -/
noncomputable section
namespace PrimeFactors.BW
open Polynomial Finset
open scoped Classical

theorem step_fibre {K : Type*} [Field K] {p n V M : ℕ} [Fact p.Prime] [CharP K p]
    {A B : K[X]} {z : K} (hb : B ≠ 0) (he : B.eval z = 0)
    (ho : rootMultiplicity z B = 1) (ha : A.eval z ≠ 0) (hlt : A.natDegree ≤ B.natDegree)
    {s : Finset K} {c : K} (hs : ∀ x ∈ s, x ^ (p^(n+1)) = x ∧ B.eval x ≠ 0 ∧
      (∑ i ∈ range (n+1), (A.eval x / B.eval x)^(p^i)) = c)
    (hM : 0 < M) (hm : M ≤ p^n*p)
    (hdim : M * (p^n + V + p * (2 * (M*B.natDegree)) + 1) < p^n * (V * p)) :
    s.card * M ≤ p^n + p^n*p*V + p * (p^n*B.natDegree) := by
  let L := clearSum A B p M (lowSet p n M)
  let E := B ^ M
  let N := topNum A B p n c
  let D := B ^ (p^n)
  have hN : N.eval z ≠ 0 := top_at_pole he ha c
  have hD : D ≠ 0 := pow_ne_zero _ hb
  have hdo : rootMultiplicity z D = p^n := by rw [show D = _ from rfl, order_pow hb, ho, mul_one]
  have hL : L.natDegree ≤ M * B.natDegree :=
    clear_deg hlt (fun i hi => (mem_filter.mp hi).2.le)
  obtain ⟨w,hne,hdeg,haux⟩ := step_aux z hN hD hdo (top_deg hlt c)
    (natDegree_pow B (p^n)).le hL (natDegree_pow B M).le hdim
  refine (count_order hne hM ?_).trans hdeg
  intro x hx
  obtain ⟨hqx,hbx,hcx⟩ := hs x hx
  let I := Ideal.span ({(X - C x)^M} : Set K[X])
  let σ := Ideal.Quotient.mk I
  have ker (P : K[X]) : σ P = 0 ↔ (X-C x)^M ∣ P :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hz : σ ((X - C x)^M) = 0 := (ker _).mpr dvd_rfl
  have hu : IsUnit (σ (E * C (E.eval x))) := by
    apply unit_of_eval σ hz
    simp only [E, eval_mul, eval_C, eval_pow]
    exact mul_ne_zero (pow_ne_zero M hbx) (pow_ne_zero M hbx)
  exact step_transfer (L := L) σ (fun P => (ker P).mp) (q_power σ hz hqx hm z) hu
    (trace_local σ hz hbx hcx) ((ker _).mpr (haux x))


theorem trace_bound (p : ℕ) [Fact p.Prime] (A B : Polynomial (ZMod p))
    (hb : B.Monic) (hsq : Squarefree B) (hcop : IsCoprime A B)
    (hlt : A.natDegree < B.natDegree) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (c : BWField p),
      (((bwFixed p (n+1)).filter fun x => aeval x B ≠ 0 ∧
        (∑ i ∈ range (n+1), (aeval x A / aeval x B) ^ (p^i)) = c).card : ℝ) ≤
        ((p^n : ℕ) : ℝ) + C * Real.sqrt (((p^n : ℕ) : ℝ) * p) := by
  let j := algebraMap (ZMod p) (BWField p)
  let U := A.map j
  let V := B.map j
  have hd : U.natDegree < V.natDegree := by
    unfold U V
    rw [natDegree_map, natDegree_map]
    exact hlt
  have hv : V ≠ 0 := (hb.map j).ne_zero
  have hdeg : V.degree ≠ 0 := by
    rw [degree_eq_natDegree hv]
    exact_mod_cast (Nat.zero_lt_of_lt hd).ne'
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root V hdeg
  have hsep : V.Separable := (PerfectField.separable_iff_squarefree.mpr hsq).map
  have ho : rootMultiplicity z V = 1 := by
    rw [← count_roots]
    exact Multiset.count_eq_one_of_mem (nodup_roots hsep) ((mem_roots hv).mpr hz)
  have hu : U.eval z ≠ 0 := by
    have hc := ((Polynomial.isCoprime_map j).mpr hcop).map (evalRingHom z)
    change IsCoprime (U.eval z) (V.eval z) at hc
    rw [show V.eval z = 0 from hz, isCoprime_zero_right] at hc
    exact hc.ne_zero
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨C,hC,hbound⟩ := parameters p V.natDegree hp
  refine ⟨C,hC,?_⟩
  intro n c
  have hp' : 0 < p := by omega
  apply hbound _ _ (by positivity)
  · exact (card_filter_le _ _).trans_eq ((bwFixed_card p n).trans (pow_succ p n))
  intro v m hm hm' hdim
  refine step_fibre (p := p) (n := n) (c := c) hv hz ho hu hd.le ?_ hm hm' hdim
  intro x hx
  obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
  refine ⟨(mem_bwFixed p (Nat.succ_pos _)).mp hx, ?_⟩
  simpa only [U,V,j,eval_map_algebraMap] using And.intro h₁ h₂

end PrimeFactors.BW
