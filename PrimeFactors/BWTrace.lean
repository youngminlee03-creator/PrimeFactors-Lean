import PrimeFactors.BWOrder

/-! Traces and their low order expansions at a point. In characteristic p
the terms of exponent at least M contribute only a constant modulo
(X - x)^M. All denominators are cleared before applying the estimate. -/
noncomputable section
namespace PrimeFactors.BW
open Polynomial Finset
open scoped Classical

variable {K : Type*} [Field K] {p n R M : ℕ}

def clearSum (A B : K[X]) (p T : ℕ) (s : Finset ℕ) : K[X] :=
  ∑ i ∈ s, A ^ (p^i) * B ^ (T - p^i)

def topNum (A B : K[X]) (p n : ℕ) (c : K) :=
  clearSum A B p (p^n) (range (n+1)) - C c * B ^ (p^n)

def lowSet (p n M : ℕ) := (range (n+1)).filter fun i => p^i < M

theorem clear_deg {A B : K[X]} (h : A.natDegree ≤ B.natDegree)
    {s : Finset ℕ} (hr : ∀ i ∈ s, p^i ≤ R) :
    (clearSum A B p R s).natDegree ≤ R*B.natDegree := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => natDegree_mul_le.trans ?_
  rw [natDegree_pow, natDegree_pow]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left (p^i) h) _).trans_eq
    (by rw [← Nat.add_mul, Nat.add_sub_of_le (hr i hi)])

theorem clear_apply {A B : K[X]} {s : Finset ℕ} (hr : ∀ i ∈ s, p^i ≤ R)
    {S : Type*} [CommRing S] (σ : K[X] →+* S) (y : S) (hy : σ A = y * σ B) :
    σ (clearSum A B p R s) = (∑ i ∈ s, y ^ (p^i)) * σ B ^ R := by
  rw [clearSum, map_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [map_mul, map_pow, map_pow, hy, mul_pow, mul_assoc,
    ← pow_add, Nat.add_sub_of_le (hr i hi)]

variable [Fact p.Prime]

theorem p_pow_le {i : ℕ} (h : i ∈ range (n+1)) : p^i ≤ p^n :=
  Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_of_lt_succ (mem_range.mp h))

theorem top_deg {A B : K[X]} (h : A.natDegree ≤ B.natDegree) (c : K) :
    (topNum A B p n c).natDegree ≤ p^n * B.natDegree := by
  exact (natDegree_sub_le _ _).trans (max_le (clear_deg h fun _ hi => p_pow_le hi)
    ((natDegree_C_mul_le _ _).trans_eq (natDegree_pow _ _)))

theorem top_at_pole {A B : K[X]} {z : K} (hb : B.eval z = 0) (ha : A.eval z ≠ 0)
    (c : K) : (topNum A B p n c).eval z ≠ 0 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [topNum, clearSum, eval_sub, eval_mul, eval_pow, hb, zero_pow (by positivity),
    mul_zero, sub_zero, eval_finset_sum, sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · rw [Nat.sub_self, pow_zero, mul_one, eval_pow]
    exact pow_ne_zero _ ha
  · intro i hi hne
    have hl : p ^ i < p ^ n := Nat.pow_lt_pow_right hp (by have := mem_range.mp hi; omega)
    rw [eval_mul, eval_pow, eval_pow, hb, zero_pow (Nat.sub_pos_of_lt hl).ne', mul_zero]


variable [CharP K p]

theorem unit_of_eval {S : Type*} [CommRing S] (σ : K[X] →+* S)
    {x : K} (hz : σ ((X-C x)^M) = 0) {P : K[X]} (hp : P.eval x ≠ 0) :
    IsUnit (σ P) := by
  have hc : IsCoprime (X-C x) P :=
    (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp hp)
  have hh := (hc.symm.pow_right (n := M)).map σ
  rw [hz, isCoprime_zero_right] at hh
  exact hh

theorem high_const {S : Type*} [CommRing S] (σ : K[X] →+* S)
    {x : K} (hz : σ ((X-C x)^M) = 0) {i : ℕ} (hi : M ≤ p^i) (P : K[X]) :
    σ P ^ (p^i) = σ (C (P.eval x)) ^ (p^i) := by
  have h : X-C x ∣ P - C (P.eval x) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
  obtain ⟨g,hg⟩ := (pow_dvd_pow (X-C x) hi).trans (pow_dvd_pow_of_dvd h (p^i))
  rw [← map_pow, ← map_pow, ← sub_eq_zero, ← map_sub,
    ← sub_pow_char_pow, hg, map_mul, hz, zero_mul]

theorem trace_reduce {S : Type*} [CommRing S] (σ : K[X] →+* S)
    {x : K} (hz : σ ((X-C x)^M) = 0) {A B : K[X]} (hB : B.eval x ≠ 0)
    {y : S} (hy : σ A = y * σ B) :
    (∑ i ∈ range (n+1), y^(p^i)) -
        σ (C (∑ i ∈ range (n+1), (A.eval x / B.eval x)^(p^i))) =
    (∑ i ∈ lowSet p n M, y^(p^i)) -
        σ (C (∑ i ∈ lowSet p n M, (A.eval x / B.eval x)^(p^i))) := by
  simp only [map_sum, map_pow, ← sum_sub_distrib]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro i hi h
  have hle : M ≤ p^i := le_of_not_gt fun he => h (mem_filter.mpr ⟨hi,he⟩)
  apply sub_eq_zero.mpr
  apply ((unit_of_eval σ hz hB).pow (p^i)).mul_right_cancel
  rw [← mul_pow, ← hy, high_const σ hz hle A, high_const σ hz hle B, ← mul_pow,
    ← map_mul, ← map_mul, div_mul_cancel₀ _ hB]


theorem trace_local {S : Type*} [CommRing S] (σ : K[X] →+* S)
    {x : K} (hz : σ ((X-C x)^M) = 0) {A B : K[X]} (hB : B.eval x ≠ 0)
    {c : K} (hc : ∑ i ∈ range (n+1), (A.eval x / B.eval x)^(p^i) = c) :
    let E := B ^ M
    let L := clearSum A B p M (lowSet p n M)
    σ (topNum A B p n c) * σ (E * C (E.eval x)) =
      σ (B ^ (p^n)) * σ (L * C (E.eval x) - E * C (L.eval x)) := by
  dsimp only
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv'.mp (unit_of_eval σ hz hB)
  let y := σ A * u
  have hy : σ A = y * σ B := by rw [show y = σ A * u from rfl, mul_assoc, hu, mul_one]
  have hr (i : ℕ) (hi : i ∈ lowSet p n M) : p^i ≤ M := (mem_filter.mp hi).2.le
  have he : (clearSum A B p M (lowSet p n M)).eval x =
      (∑ i ∈ lowSet p n M, (A.eval x / B.eval x)^(p^i)) * B.eval x ^ M :=
    clear_apply hr (evalRingHom x) _ (show A.eval x = _ from (div_mul_cancel₀ _ hB).symm)
  have h := trace_reduce (p := p) (n := n) σ hz hB hy
  rw [hc] at h
  rw [topNum, map_sub, clear_apply (fun _ h => p_pow_le h) σ y hy,
    map_mul, map_pow, ← sub_mul, h, he, map_mul, map_sub, map_mul, map_mul,
    clear_apply hr σ y hy]
  simp only [map_pow, eval_pow, map_mul]
  ring

theorem q_power {S : Type*} [CommRing S] (σ : K[X] →+* S)
    {x : K} (hz : σ ((X-C x)^M) = 0) (hx : x ^ (p^(n+1)) = x)
    (hm : M ≤ p^n*p) (z : K) :
    σ ((X-C z)^(p^n*p)) = σ (C (x-z^(p^n*p))) := by
  rw [← pow_succ, sub_pow_char_pow, map_sub, map_pow, map_pow,
    high_const (p := p) σ hz (by rw [pow_succ]; exact hm) X, eval_X,
    ← map_pow, ← map_pow, ← map_pow, hx, ← map_sub, ← map_pow, ← map_sub]

end PrimeFactors.BW
