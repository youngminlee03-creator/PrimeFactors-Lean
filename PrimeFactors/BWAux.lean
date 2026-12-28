import PrimeFactors.BWOrder
import PrimeFactors.BWDimension

/-!
# The auxiliary polynomial at a simple pole

The bivariate polynomial uses the second variable for a displacement.
After imposing vanishing through order M−1, specialization at x−X gives
the divisibility needed at each x. Distinct orders at z ensure the
corresponding univariate polynomial is nonzero.
-/

noncomputable section
namespace PrimeFactors.BW
open Polynomial Finset

variable {K : Type*} [Field K] {R V p M d : ℕ}

private def auxTerm (z : K) (L E : K[X]) (t : Ix R V p) : K[X][X] :=
  (C (X-C z)) ^ t.1.val * (liftAt (X-C (z^(R*p)))) ^ t.2.1.val *
    (C L * liftAt E - C E * liftAt L) ^ (p-1-t.2.2.val) *
    (C E * liftAt E) ^ t.2.2.val

private theorem auxTerm_tight (z : K) {L E : K[X]} (hL : L.natDegree ≤ M*d)
    (hE : E.natDegree ≤ M*d) (t : Ix R V p) :
    Tight (auxTerm z L E t) (R + V + p * (2 * (M*d))) := by
  have hf : Tight (C (X-C z)) 1 := tight_C (natDegree_X_sub_C _).le
  have hg : Tight (liftAt (X-C (z^(R*p)))) 1 :=
    (tight_lift _).mono (natDegree_X_sub_C _).le
  have hl := (tight_lift L).mono hL
  have he := (tight_lift E).mono hE
  have hn := ((tight_C hL).mul he).sub ((tight_C hE).mul hl)
  have hd := (tight_C hE).mul he
  apply ((((hf.pow t.1.val).mul (hg.pow t.2.1.val)).mul
    (hn.pow (p-1-t.2.2.val))).mul (hd.pow t.2.2.val)).mono
  rw [Nat.mul_one, Nat.mul_one, Nat.add_assoc (_ + _) _ _, ← Nat.add_mul, two_mul]
  exact Nat.add_le_add (Nat.add_le_add t.1.isLt.le t.2.1.isLt.le)
    (Nat.mul_le_mul_right _ (by omega))

theorem step_aux (z : K) {N D L E : K[X]} (hn : N.eval z ≠ 0) (hd : D ≠ 0)
    (ho : rootMultiplicity z D = R) (hN : N.natDegree ≤ R*d) (hD : D.natDegree ≤ R*d)
    (hL : L.natDegree ≤ M*d) (hE : E.natDegree ≤ M*d)
    (hdim : M * (R + V + p * (2 * (M*d)) + 1) < R * (V * p)) :
    ∃ c : Ix R V p → K, (∑ t, c t • term z N D t) ≠ 0 ∧
      (∑ t, c t • term z N D t).natDegree ≤ R + R*p*V + p*(R*d) ∧
      ∀ x : K, (X-C x)^M ∣ ∑ t : Ix R V p, c t •
        ((X-C z)^t.1.val * (C (x-z^(R*p)))^t.2.1.val *
          (L * C (E.eval x) - E * C (L.eval x))^(p-1-t.2.2.val) *
          (E * C (E.eval x))^t.2.2.val) := by
  have hh : M * (R + V + p * (2 * (M*d)) + 1) < Fintype.card (Ix R V p) := by
    simpa only [Ix, Fintype.card_prod, Fintype.card_fin] using hdim
  obtain ⟨c, hc, hdiv⟩ := auxiliary (auxTerm z L E) (auxTerm_tight z hL hE) hh
  refine ⟨c, term_sum_ne z hn hd ho hc, ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun t _ =>
      (natDegree_smul_le _ _).trans (term_deg z hN hD t)
  intro x
  have h := eval_dvd (x := C x - X) hdiv
  simp only [eval_pow, eval_X, eval_finset_sum, eval_smul, auxTerm, eval_mul, eval_C,
    eval_lift, eval_sub] at h
  have hneg : X - C x ∣ C x - X := by rw [← neg_sub, neg_dvd]
  exact (pow_dvd_pow_of_dvd hneg M).trans h

end PrimeFactors.BW
