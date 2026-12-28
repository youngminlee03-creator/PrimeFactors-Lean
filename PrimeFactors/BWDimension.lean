import PrimeFactors.BWBase

/-!
# An auxiliary polynomial by linear dependence

A bound D on the inner degrees makes vanishing of the first M outer
coefficients a system of at most M(D+1) scalar linear equations.
-/

noncomputable section
namespace PrimeFactors.BW
open Polynomial Finset

variable {K : Type*} [Field K]

/-- A common bound on the degrees of the coefficient polynomials. -/
def Tight (P : K[X][X]) (D : ℕ) : Prop := ∀ j : ℕ, (P.coeff j).natDegree ≤ D

theorem tight_C {P : K[X]} {D : ℕ} (h : P.natDegree ≤ D) : Tight (C P) D := by
  intro j
  rw [coeff_C]
  split
  · exact h
  · simp

variable {a b : ℕ} {P Q : K[X][X]}

theorem Tight.mono (h : Tight P a) (hab : a ≤ b) : Tight P b :=
  fun j => (h j).trans hab

theorem Tight.sub (h : Tight P a) (g : Tight Q a) : Tight (P-Q) a := by
  intro j
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (h j) (g j))

theorem Tight.mul (h : Tight P a) (g : Tight Q b) : Tight (P*Q) (a+b) := by
  intro j
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_mul_le.trans (Nat.add_le_add (h i.1) (g i.2))

theorem Tight.pow (h : Tight P a) (k : ℕ) : Tight (P^k) (k*a) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.zero_mul, ← C_1]
    exact tight_C (by simp)
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul h

/-- Substitute the sum of the two indeterminates. -/
def liftAt (P : K[X]) : K[X][X] := P.eval₂ (C.comp C) (C X + X)

theorem tight_lift (P : K[X]) : Tight (liftAt P) P.natDegree := by
  have hX : Tight (C X + X : K[X][X]) 1 := by
    intro j
    rw [coeff_add]
    refine (natDegree_add_le _ _).trans (max_le (tight_C natDegree_X.le j) ?_)
    rw [coeff_X]
    split <;> simp
  intro j
  rw [liftAt, eval₂_eq_sum_range, finset_sum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hc : Tight (C (C (P.coeff i))) 0 := tight_C (natDegree_C _).le
  exact (hc.mul (hX.pow i)).mono (by simpa using Nat.le_of_lt_succ (mem_range.mp hi)) j

theorem eval_lift (P : K[X]) (x : K) : (liftAt P).eval (C x-X) = C (P.eval x) := by
  rw [liftAt, eval₂_eq_sum_range, eval_finset_sum, eval_eq_sum_range, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, RingHom.comp_apply, eval_C, eval_pow, eval_add, eval_C, eval_X,
    add_sub_cancel, map_mul, map_pow]

/-- Impose all low-order vanishing conditions simultaneously. -/
theorem auxiliary {ι : Type*} [Fintype ι] {D M : ℕ} (F : ι → K[X][X])
    (hF : ∀ i, Tight (F i) D) (hdim : M * (D+1) < Fintype.card ι) :
    ∃ c : ι → K, (∃ i, c i ≠ 0) ∧ X ^ M ∣ ∑ i, c i • F i := by
  let v : ι → (Fin M × Fin (D+1) → K) := fun i j =>
    ((F i).coeff j.1).coeff j.2
  have hdep : ¬ LinearIndependent K v := by
    intro h
    have hc := h.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc
    exact hdim.not_ge hc
  obtain ⟨c, hc, hne⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨c, hne, X_pow_dvd_iff.mpr ?_⟩
  intro j hj
  ext k
  simp only [finset_sum_coeff, coeff_smul, smul_eq_mul, coeff_zero]
  by_cases hk : k ≤ D
  · have he := congrFun hc (⟨j, hj⟩, ⟨k, Nat.lt_succ_of_le hk⟩)
    simpa only [sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] using he
  · exact sum_eq_zero fun i _ => by
      rw [coeff_eq_zero_of_natDegree_lt ((hF i j).trans_lt (not_le.mp hk)), mul_zero]

end PrimeFactors.BW
