import PrimeFactors.CramerPower

/-!
# Size bounds for the integral change of generator

The j-th column of the generator matrix is bounded by a constant times
(2B)^j. Multiplying a Cramer numerator by t^j amounts to scaling just
its replaced column, so the same determinant estimate applies.
-/

noncomputable section
namespace PrimeFactors
open Polynomial NumberField Matrix Finset

private theorem int_det_bound {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    {C T : ℝ} (h : ∀ i j, |(M i j : ℝ)| ≤ C * T ^ (j : ℕ)) :
    |(M.det : ℝ)| ≤ (d.factorial : ℝ) * C ^ d * T ^ (d.choose 2) := by
  rw [det_apply', Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  have hsum : ∑ i : Fin d, (i : ℕ) = d.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun n => n), sum_range_id, Nat.choose_two_right]
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), C ^ d * T ^ (d.choose 2) := by
      refine sum_le_sum fun σ _ => ?_
      have hs : |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;> simp [he]
      rw [Int.cast_mul, abs_mul, Int.cast_prod, abs_prod]
      simp only [Int.cast_id, hs, one_mul]
      apply (prod_le_prod (s := univ) (fun _ _ => abs_nonneg _)
        (fun i _ => h (σ i) i)).trans_eq
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        prod_pow_eq_pow_sum, hsum]
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc]

private theorem cramer_eval_term {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (v : Fin d → ℤ)
    {C T : ℝ} (h : ∀ i j, |(M i j : ℝ)| ≤ C * T ^ (j : ℕ))
    (hv : ∀ i, |(v i : ℝ)| ≤ C) {t : ℤ} (ht : |(t : ℝ)| ≤ T) (j : Fin d) :
    |((M.cramer v j * t ^ (j : ℕ) : ℤ) : ℝ)| ≤
      (d.factorial : ℝ) * C ^ d * T ^ (d.choose 2) := by
  rw [cramer_apply, mul_comm, ← det_updateCol_smul]
  apply int_det_bound
  intro i k
  by_cases he : k = j
  · subst k
    rw [updateCol_self, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow,
      abs_mul, abs_pow, mul_comm]
    exact mul_le_mul (hv i) (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity)
      ((abs_nonneg _).trans (hv i))
  · rw [updateCol_ne he]
    exact h i k

section Basis
variable {A : Type} [CommRing A]

/-- The value of a fixed linear functional on u^n grows at most as T^n
when u is a polynomial in z of bounded degree with coefficients at most T. -/
private theorem functional_bound (z : A) (d n : ℕ) (L : A →ₗ[ℤ] ℤ) :
    ∃ C : ℝ, ∀ (P : ℤ[X]) (T : ℝ), 0 ≤ T → P.natDegree < d →
      (∀ i, |(P.coeff i : ℝ)| ≤ T) → |(L ((aeval z P) ^ n) : ℝ)| ≤ C * T ^ n := by
  induction n generalizing L with
  | zero =>
    exact ⟨|(L 1 : ℝ)|, fun _ _ _ _ _ => by simp⟩
  | succ n ih =>
    choose C hC using fun i : ℕ => ih (L.comp (LinearMap.mulRight ℤ (z ^ i)))
    refine ⟨∑ i ∈ range d, C i, ?_⟩
    intro P T hT hd hc
    have he : L ((aeval z P) ^ (n+1)) =
        ∑ i ∈ range d, P.coeff i * L ((aeval z P) ^ n * z ^ i) := by
      rw [pow_succ]
      nth_rw 2 [aeval_eq_sum_range' hd]
      simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    rw [he, Int.cast_sum, Finset.sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun i _ => ?_
    have hi : |(L ((aeval z P) ^ n * z ^ i) : ℝ)| ≤ C i * T ^ n :=
      hC i P T hT hd hc
    rw [Int.cast_mul, abs_mul, pow_succ, ← mul_assoc, mul_comm]
    exact mul_le_mul hi (hc i) (abs_nonneg _) ((abs_nonneg _).trans hi)

private theorem basis_growth (b : PowerBasis ℤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ i, |(b.basis.equivFun b.gen i : ℝ)| ≤ C) ∧
      ∀ (P : ℤ[X]) (T : ℝ), 0 ≤ T → P.natDegree < b.dim →
        (∀ i, |(P.coeff i : ℝ)| ≤ T) →
        ∀ i j, |(generatorMatrix b (aeval b.gen P) i j : ℝ)| ≤ C * T ^ (j : ℕ) := by
  choose C hC using fun ij : Fin b.dim × Fin b.dim =>
    functional_bound b.gen b.dim ij.2 (b.basis.coord ij.1)
  obtain ⟨M, hM⟩ := (Set.finite_range C).bddAbove
  obtain ⟨N, hN⟩ := (Set.finite_range fun i => |(b.basis.equivFun b.gen i : ℝ)|).bddAbove
  refine ⟨max (max 1 N) M, le_max_of_le_left (le_max_left _ _), ?_, ?_⟩
  · exact fun i => le_max_of_le_left (le_max_of_le_right (hN (Set.mem_range_self i)))
  intro P T hT hd hc i j
  have hc' : C (i, j) ≤ M := hM (Set.mem_range_self _)
  have hcoord := hC (i, j) P T hT hd hc
  rw [Module.Basis.coord_apply] at hcoord
  rw [generatorMatrix, of_apply, Module.Basis.equivFun_apply]
  exact hcoord.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right hc') (by positivity))

private theorem abs_eval_cramerPolynomial (b : PowerBasis ℤ A) (u : A) (t : ℤ) :
    |(((cramerPolynomial b u).eval t : ℤ) : ℝ)| =
      |∑ j : Fin b.dim, ((cramerNumerators b u j * t ^ (j : ℕ) : ℤ) : ℝ)| := by
  unfold cramerPolynomial
  split <;> simp only [eval_neg, Int.cast_neg, abs_neg, vectorPoly, eval_finset_sum,
    eval_monomial, Int.cast_sum]

theorem cramer_basis_bound (b : PowerBasis ℤ A) :
    ∃ M : ℝ, 0 < M ∧ ∀ (B : ℝ) (P : ℤ[X]) (t : ℤ), 0 ≤ B → P.natDegree < b.dim →
      (∀ i, |(P.coeff i : ℝ)| ≤ 2 * B) → |(t : ℝ)| ≤ 2 * B →
      (cramerDenominator b (aeval b.gen P) : ℝ) +
        |(((cramerPolynomial b (aeval b.gen P)).eval t : ℤ) : ℝ)| ≤ M * B ^ (b.dim.choose 2) := by
  obtain ⟨C, hC, hv, hg⟩ := basis_growth b
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hf : 0 < (b.dim.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨(1 + (b.dim : ℝ)) * b.dim.factorial * C ^ b.dim * 2 ^ (b.dim.choose 2),
    by positivity, ?_⟩
  intro B P t hB hd hc ht
  let u := aeval b.gen P
  have h := hg P (2 * B) (by positivity) hd hc
  let L := (b.dim.factorial : ℝ) * C ^ b.dim * (2 * B) ^ (b.dim.choose 2)
  have hsum : |(((cramerPolynomial b u).eval t : ℤ) : ℝ)| ≤ b.dim * L := by
    rw [abs_eval_cramerPolynomial]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j : Fin b.dim, L := sum_le_sum fun j _ =>
        cramer_eval_term (generatorMatrix b u) (b.basis.equivFun b.gen) h hv ht j
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [cramerDenominator, Int.cast_abs]
  apply (add_le_add (int_det_bound _ h) hsum).trans_eq
  unfold L
  rw [mul_pow]
  ring

end Basis

/-- The denominator and the value at -t obey the same bound of degree
d choose 2, uniformly in the coefficients and in t. -/
theorem shortCramer_bound {K : Type} [Field K] [NumberField K] (θ : 𝓞 K) {d : ℕ}
    (hd : (minpoly ℤ θ).natDegree = d) :
    ∃ M : ℝ, 0 < M ∧ ∀ (B : ℝ) (P : ℤ[X]) (t : ℤ), 0 ≤ B → P.natDegree < d →
      (∀ i, |(P.coeff i : ℝ)| ≤ 2 * B) → |(t : ℝ)| ≤ 2 * B →
      (shortDenominator θ P : ℝ) + |(((shortCramer θ P).eval (-t) : ℤ) : ℝ)| ≤
        M * B ^ (d.choose 2) := by
  subst d
  obtain ⟨M, hM, hm⟩ := cramer_basis_bound (Algebra.adjoin.powerBasis' θ.isIntegral)
  refine ⟨M, hM, fun B P t hB hP hc ht => hm B P (-t) hB hP hc ?_⟩
  rwa [Int.cast_neg, abs_neg]

end PrimeFactors
