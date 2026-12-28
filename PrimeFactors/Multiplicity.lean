import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Choose

namespace PrimeFactors

/-- Section 4. A family of distinct sets of prime divisors of `m` above
`X ^ (1/D)` has at most `2 ^ (D * b)` members when `m ≤ X ^ b`.
For the manuscript take `m = |F(n)|`, `D = d² + d + 2` and `b = d + 1`. -/
theorem multiplicity_bound (T : Finset (Finset ℕ)) (m : ℕ) (X : ℝ) (D b : ℕ)
    (hD : 0 < D) (hX : 1 < X) (hm : 0 < m) (hg : (m : ℝ) ≤ X ^ b)
    (ht : ∀ s ∈ T, ∀ p ∈ s, p.Prime ∧ p ∣ m ∧ X ^ (1 / (D : ℝ)) < (p : ℝ)) :
    T.card ≤ 2 ^ (D * b) := by
  let P := m.primeFactors.filter fun p : ℕ => X ^ (1 / (D : ℝ)) < (p : ℝ)
  have hT : T ⊆ P.powerset := by
    intro s hs
    apply Finset.mem_powerset.mpr
    intro p hp
    obtain ⟨hp', hdiv, hlarge⟩ := ht s hs p hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp', hdiv, hm.ne'⟩, hlarge⟩
  have hdvd : (∏ p ∈ P, p) ∣ m :=
    (Finset.prod_dvd_prod_of_subset P m.primeFactors (fun p => p)
      (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m)
  have hx : 0 ≤ X := le_trans zero_le_one hX.le
  have hpow : (X ^ (1 / (D : ℝ))) ^ P.card ≤ X ^ b := by
    calc
      _ = ∏ _p ∈ P, X ^ (1 / (D : ℝ)) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ P, (p : ℝ) :=
        Finset.prod_le_prod (fun _ _ => Real.rpow_nonneg hx _)
          (fun _ hp => (Finset.mem_filter.mp hp).2.le)
      _ ≤ (m : ℝ) := by
        rw [← Nat.cast_prod]
        exact Nat.cast_le.mpr (Nat.le_of_dvd hm hdvd)
      _ ≤ X ^ b := hg
  have hcard : P.card ≤ D * b := by
    have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
    rw [← Real.rpow_mul_natCast hx, ← Real.rpow_natCast X b, Real.rpow_le_rpow_left_iff hX,
      div_mul_eq_mul_div, one_mul, div_le_iff₀ hD', mul_comm (b : ℝ)] at hpow
    exact_mod_cast hpow
  calc
    T.card ≤ P.powerset.card := Finset.card_le_card hT
    _ = 2 ^ P.card := Finset.card_powerset P
    _ ≤ 2 ^ (D * b) := Nat.pow_le_pow_right (by decide) hcard

/-- The bound for actual pairs `(p, Q)` with `p * Q ∣ m`. Writing `Q` as a product
of a finite set of smaller primes expresses the squarefreeness and separation
of the two prime ranges used in the manuscript. -/
theorem pair_multiplicity_bound (A : Finset (ℕ × ℕ)) (m : ℕ) (X : ℝ) (D b : ℕ)
    (hD : 0 < D) (hX : 1 < X) (hm : 0 < m) (hg : (m : ℝ) ≤ X ^ b)
    (hp : ∀ a ∈ A, a.1.Prime ∧ X ^ (1 / (D : ℝ)) < (a.1 : ℝ))
    (hQ : ∀ a ∈ A, ∃ s : Finset ℕ, (∏ q ∈ s, q) = a.2 ∧
      ∀ q ∈ s, q.Prime ∧ X ^ (1 / (D : ℝ)) < (q : ℝ) ∧ q < a.1)
    (hdvd : ∀ a ∈ A, a.1 * a.2 ∣ m) : A.card ≤ 2 ^ (D * b) := by
  choose! Q hprod hsmall using hQ
  let S : ℕ × ℕ → Finset ℕ := fun a => insert a.1 (Q a)
  have hmul (a : ℕ × ℕ) (ha : a ∈ A) : (∏ q ∈ S a, q) = a.1 * a.2 := by
    have hnot : a.1 ∉ Q a := fun h => lt_irrefl _ (hsmall a ha _ h).2.2
    unfold S
    rw [Finset.prod_insert hnot, hprod a ha]
  have hmem (a : ℕ × ℕ) (ha : a ∈ A) (q : ℕ) (hq : q ∈ S a) :
      q.Prime ∧ X ^ (1 / (D : ℝ)) < (q : ℝ) ∧ q ≤ a.1 := by
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact ⟨(hp a ha).1, (hp a ha).2, le_rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hsmall a ha q h
      exact ⟨h1, h2, h3.le⟩
  -- The largest prime recovers p, and the product then recovers Q.
  have hself (a : ℕ × ℕ) : a.1 ∈ S a := Finset.mem_insert_self ..
  have hinj : Set.InjOn S A := by
    intro a ha c hc heq
    have hfirst : a.1 = c.1 := by
      apply le_antisymm
      · exact (hmem c hc a.1 (heq ▸ hself a)).2.2
      · exact (hmem a ha c.1 (heq.symm ▸ hself c)).2.2
    apply Prod.ext hfirst
    apply Nat.eq_of_mul_eq_mul_left (hp a ha).1.pos
    rw [← hmul a ha, heq, hmul c hc, hfirst]
  rw [← Finset.card_image_of_injOn hinj]
  apply multiplicity_bound _ m X D b hD hX hm hg
  intro s hs q hq
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
  have hdiv : q ∣ (∏ r ∈ S a, r) := Finset.dvd_prod_of_mem (fun r => r) hq
  rw [hmul a ha] at hdiv
  exact ⟨(hmem a ha q hq).1, hdiv.trans (hdvd a ha), (hmem a ha q hq).2.1⟩

end PrimeFactors
