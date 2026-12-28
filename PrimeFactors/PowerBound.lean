import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The power-sum argument for complete sums

A logarithmic-derivative recurrence gives a polynomial P. Absolute
convergence forces every zero of P to lie outside the open disk of
radius 1 / √p. To handle repeated roots, cancel all but one copy of
the linear factor in the coefficient identity before evaluating it.
The known root 1 contributes just one to the first coefficient.
-/

noncomputable section
namespace PrimeFactors
open Finset Polynomial

/-- Coefficient identity A = P · ∑ S(n+1) X^n. -/
private def SeriesIdentity (S : ℕ → ℂ) (P A : ℂ[X]) : Prop :=
  ∀ n : ℕ, A.coeff n = ∑ i ∈ range (n+1), P.coeff (n-i) * S (i+1)

private theorem series_cancel {S : ℕ → ℂ} {P A : ℂ[X]} {z : ℂ} (hz : z ≠ 0)
    (h : SeriesIdentity S ((X - C z) * P) ((X - C z) * A)) :
    SeriesIdentity S P A := by
  intro n
  induction n with
  | zero =>
    have he := h 0
    simp [sub_mul, mul_assoc] at he
    simpa using he.resolve_right hz
  | succ n ih =>
    have he := h (n+1)
    simp only [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul, sum_sub_distrib] at he
    have hx : ∑ i ∈ range (n+1+1), (X * P).coeff (n+1-i) * S (i+1) = A.coeff n := by
      rw [sum_range_succ, Nat.sub_self, coeff_X_mul_zero, zero_mul, add_zero, ih]
      refine sum_congr rfl fun i hi => ?_
      have hle := mem_range.mp hi
      rw [show n+1-i = n-i+1 by omega, coeff_X_mul]
    rw [hx, sub_right_inj] at he
    simp_rw [mul_assoc, ← mul_sum] at he
    exact mul_left_cancel₀ hz he

private theorem series_cancel_pow {S : ℕ → ℂ} {P A : ℂ[X]} {z : ℂ} (hz : z ≠ 0) (k : ℕ)
    (h : SeriesIdentity S ((X - C z)^k * P) ((X - C z)^k * A)) :
    SeriesIdentity S P A := by
  induction k with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', mul_assoc, mul_assoc] at h
    exact ih (series_cancel hz h)

private theorem series_eval {S : ℕ → ℂ} {P A : ℂ[X]} {z : ℂ}
    (h : SeriesIdentity S P A)
    (hs : Summable (fun n : ℕ => ‖S (n+1) * z^n‖)) :
    A.eval z = (∑' n : ℕ, S (n+1) * z^n) * P.eval z := by
  have hpoly (Q : ℂ[X]) : Q.eval z = ∑' n : ℕ, Q.coeff n * z^n := by
    rw [eval_eq_sum_range]
    symm
    apply tsum_eq_sum
    intro i hi
    rw [mem_range] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < i), zero_mul]
  have hP : Summable (fun n : ℕ => ‖P.coeff n * z^n‖) := by
    apply summable_of_ne_finset_zero (s := range (P.natDegree + 1))
    intro i hi
    rw [mem_range] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i), zero_mul, norm_zero]
  rw [hpoly A, hpoly P, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs hP]
  refine tsum_congr fun n => ?_
  rw [h n, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have he : z^i * z^(n-i) = z^n := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  calc
    _ = P.coeff (n-i) * S (i+1) * (z^i * z^(n-i)) := by rw [he]
    _ = _ := by ring

private theorem series_summable {S : ℕ → ℂ} {p : ℕ} {z : ℂ}
    (hg : ∃ C : ℝ, ∀ n : ℕ, ‖S (n+1)‖ ≤ C * Real.sqrt ((p : ℝ)^(n+1)))
    (hz : Real.sqrt (p : ℝ) * ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖S (n+1) * z ^ n‖) := by
  obtain ⟨D, hD⟩ := hg
  have hs := (summable_geometric_of_lt_one (by positivity) hz).mul_left (D * Real.sqrt p)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
  have he : Real.sqrt ((p : ℝ)^(n+1)) = (Real.sqrt (p : ℝ))^(n+1) := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg (p : ℝ)) (n+1)),
      pow_right_comm, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_right (hD n) (pow_nonneg (norm_nonneg z) n)).trans_eq ?_
  rw [he, pow_succ, mul_pow]
  ring

/-- Inside the disk of convergence, a zero of multiplicity k+1
would force the remaining factor to vanish there as well. -/
private theorem root_exclusion {P : ℂ[X]} {S : ℕ → ℂ} {p : ℕ}
    (h0 : P.coeff 0 = 1) (hrec : SeriesIdentity S P P.derivative)
    (hg : ∃ C : ℝ, ∀ n : ℕ, ‖S (n+1)‖ ≤ C * Real.sqrt ((p : ℝ)^(n+1)))
    (z : ℂ) (hz : P.IsRoot z) : 1 ≤ Real.sqrt (p : ℝ) * ‖z‖ := by
  by_contra! hsmall
  have hp : P ≠ 0 := fun he => by simp [he] at h0
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, IsRoot.def, ← coeff_zero_eq_eval_zero, h0] at hz
    exact one_ne_zero hz
  obtain ⟨Q, hQ, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hp z
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hp).mpr hz).ne'
  rw [hk] at hQ
  let A := C ((k : ℂ) + 1) * Q + (X - C z) * Q.derivative
  have hd : P.derivative = (X - C z)^k * A := by
    rw [hQ, derivative_mul, derivative_pow_succ, derivative_X_sub_C, pow_succ]
    unfold A
    ring
  rw [hd, hQ, pow_succ, mul_assoc] at hrec
  have hc : SeriesIdentity S ((X - C z) * Q) A := series_cancel_pow hz0 k hrec
  have he := series_eval hc (series_summable hg hsmall)
  simp only [A, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero,
    mul_zero] at he
  have hk0 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  exact hn (dvd_iff_isRoot.mpr (IsRoot.def.mpr ((mul_eq_zero.mp he).resolve_left hk0)))

private theorem linear_factor_bound {P Q : ℂ[X]} {z : ℂ} {R : ℝ}
    (he : P = (X - C z) * Q) (hz : 1 ≤ R * ‖z‖) :
    ‖P.coeff 1‖ ≤ R * ‖P.coeff 0‖ + ‖z‖ * ‖Q.coeff 1‖ := by
  rw [he, sub_mul, coeff_sub, coeff_sub, coeff_X_mul_zero, coeff_C_mul, coeff_C_mul,
    zero_sub, norm_neg, norm_mul, ← mul_assoc]
  have he1 : (X * Q).coeff 1 = Q.coeff 0 := coeff_X_mul Q 0
  rw [he1]
  exact (norm_sub_le _ _).trans (add_le_add (le_mul_of_one_le_left (norm_nonneg _) hz)
    (norm_mul _ _).le)

/-- A bound on each inverse root bounds the linear coefficient of a
polynomial relative to its constant term, counting multiplicities. -/
private theorem first_coeff_bound {R : ℝ} (hR : 0 ≤ R) (n : ℕ) {P : ℂ[X]}
    (hd : P.natDegree ≤ n) (hroot : ∀ z : ℂ, P.IsRoot z → 1 ≤ R * ‖z‖) :
    ‖P.coeff 1‖ ≤ (n : ℝ) * R * ‖P.coeff 0‖ := by
  induction n generalizing P with
  | zero => simp [coeff_eq_zero_of_natDegree_lt (show P.natDegree < 1 by omega)]
  | succ n ih =>
    by_cases h : P.natDegree = 0
    · rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < 1 by omega), norm_zero]
      positivity
    have hp : P ≠ 0 := fun he => h (he ▸ natDegree_zero)
    have hdeg : 0 < P.degree := by
      rw [degree_eq_natDegree hp]
      exact_mod_cast Nat.pos_of_ne_zero h
    obtain ⟨z, hz⟩ := Complex.exists_root hdeg
    obtain ⟨Q, he⟩ := dvd_iff_isRoot.mpr hz
    have hq : Q ≠ 0 := fun hq => hp (by rw [he, hq, mul_zero])
    rw [he, natDegree_mul (X_sub_C_ne_zero _) hq, natDegree_X_sub_C] at hd
    have hQ := ih (P := Q) (by omega) fun w hw => hroot w (by
      rw [he, IsRoot.def, eval_mul, IsRoot.def.mp hw, mul_zero])
    refine (linear_factor_bound he (hroot _ hz)).trans
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hQ (norm_nonneg z))).trans_eq ?_)
    rw [he, sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, norm_neg, norm_mul,
      Nat.cast_succ]
    ring

/-- Separate the known root 1 before applying the estimate to the others. -/
private theorem first_coeff_bound_at_one {R : ℝ} (hR : 0 ≤ R) (n : ℕ) {P : ℂ[X]}
    (hd : P.natDegree ≤ n+1) (h0 : P.coeff 0 = 1) (h1 : P.eval 1 = 0)
    (hroot : ∀ z : ℂ, P.IsRoot z → 1 ≤ R * ‖z‖) :
    ‖P.coeff 1‖ ≤ (n : ℝ) * R + 1 := by
  obtain ⟨Q, he⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr h1)
  have hq : Q ≠ 0 := fun hq => by simp [he, hq] at h0
  rw [he, natDegree_mul (X_sub_C_ne_zero _) hq, natDegree_X_sub_C] at hd
  have hQ := first_coeff_bound hR n (P := Q) (by omega) fun w hw => hroot w (by
    rw [he, IsRoot.def, eval_mul, IsRoot.def.mp hw, mul_zero])
  have hQ0 : ‖Q.coeff 0‖ = 1 := by
    have hnorm := congrArg norm h0
    simpa [he, sub_mul] using hnorm
  rw [hQ0, mul_one] at hQ
  have h := linear_factor_bound (R := 1) he (by simp)
  rw [h0, norm_one, one_mul, one_mul, add_comm] at h
  exact h.trans (add_le_add hQ le_rfl)

/-- A nonuniform square-root estimate for all extension degrees gives
the sharp first-sum bound once the degree and trivial root are known. -/
theorem power_bound {S a : ℕ → ℂ} {p d : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d) (ha : a 0 = 1)
    (hvan : ∀ n, 2*d ≤ n → a n = 0) (hsum : ∑ i ∈ Finset.range (2*d), a i = 0)
    (hrec : ∀ n : ℕ, (n+1 : ℂ) * a (n+1) =
      ∑ i ∈ Finset.range (n+1), a (n-i) * S (i+1))
    (hg : ∃ C : ℝ, ∀ n : ℕ, ‖S (n+1)‖ ≤ C * Real.sqrt ((p : ℝ)^(n+1))) :
    ‖S 1‖ ≤ (2 * (d : ℝ)-2) * Real.sqrt p + 1 := by
  let P := ∑ i ∈ range (2*d), monomial i (a i)
  have hc (n : ℕ) : P.coeff n = a n := by
    unfold P
    rw [finset_sum_coeff]
    simp only [coeff_monomial, sum_ite_eq', mem_range]
    split
    · rfl
    · next h => exact (hvan n (not_lt.mp h)).symm
  have h0 := (hc 0).trans ha
  have h1 : P.eval 1 = 0 := by
    simpa [P, eval_finset_sum, eval_monomial] using hsum
  have hD : P.natDegree ≤ (2*d - 2) + 1 := by
    exact natDegree_le_iff_coeff_eq_zero.mpr fun n hn => (hc n).trans (hvan n (by omega))
  have hderiv : SeriesIdentity S P P.derivative := by
    intro n
    simp only [coeff_derivative, hc, mul_comm (a (n+1)) (n+1 : ℂ)]
    exact hrec n
  have hS : P.coeff 1 = S 1 := by
    rw [hc]
    simpa [ha] using hrec 0
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := first_coeff_bound_at_one (Real.sqrt_pos.mpr hp').le _ hD h0 h1
    (root_exclusion h0 hderiv hg)
  rw [hS, Nat.cast_sub (by omega)] at h
  simpa using h

end PrimeFactors
