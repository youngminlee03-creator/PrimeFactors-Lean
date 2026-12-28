import PrimeFactors.BWBase

/-!
# Euler recurrence for weights on the algebraic closure of a prime field

For each monic polynomial M of degree N, mark one of its N roots, counted
with multiplicity. If x is the marked root, each available copy of its
minimal polynomial corresponds to a return time of Frobenius. Removing the
corresponding power of the minimal polynomial gives the Euler recurrence.
-/

noncomputable section
namespace PrimeFactors
open Polynomial Finset Function
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

private theorem bw_integral (x : BWField p) : IsIntegral (ZMod p) x :=
  Algebra.IsIntegral.isIntegral x

private theorem bw_degree_period (x : BWField p) :
    IsPeriodicPt (frobenius (BWField p) p) (minpoly (ZMod p) x).natDegree x := by
  have hi := bw_integral p x
  let K := IntermediateField.adjoin (ZMod p) ({x} : Set (BWField p))
  letI : FiniteDimensional (ZMod p) K := IntermediateField.adjoin.finiteDimensional hi
  letI : Finite K := Module.finite_of_finite (ZMod p)
  letI : Fintype K := Fintype.ofFinite K
  let a : K := IntermediateField.AdjoinSimple.gen (ZMod p) x
  have h := FiniteField.pow_card a
  rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card,
    show Module.finrank (ZMod p) K = _ from IntermediateField.adjoin.finrank hi] at h
  have he := congrArg (fun t : K => (t : BWField p)) h
  dsimp only at he
  rw [IntermediateField.coe_pow] at he
  change (frobenius (BWField p) p)^[(minpoly (ZMod p) x).natDegree] x = x
  rw [iterate_frobenius]
  exact he

/-- A completed orbit yields a polynomial defined over the prime field. -/
private theorem bw_orbit_dvd (x : BWField p) {m : ℕ} (hm : 0 < m)
    (hret : x ^ (p ^ m) = x) :
    ∃ Q : Polynomial (ZMod p), Q.Monic ∧ Q.natDegree = m ∧ minpoly (ZMod p) x ∣ Q ∧
      Q.map (algebraMap (ZMod p) (BWField p)) =
        ∏ i ∈ range m, (X - C (x ^ (p ^ i))) := by
  let f (i : ℕ) := (X - C (x ^ (p ^ i)) : Polynomial (BWField p))
  let P := ∏ i ∈ range m, f i
  have hper : f m = f 0 := by simp only [f, hret, pow_zero, pow_one]
  have hfix : P.map (frobenius (BWField p) p) = P := by
    have hstep (i : ℕ) : (f i).map (frobenius (BWField p) p) = f (i+1) := by
      rw [show f i = X - C (x ^ (p ^ i)) from rfl, Polynomial.map_sub, map_X, map_C,
        frobenius_def, ← pow_mul, ← pow_succ]
    unfold P
    rw [Polynomial.map_prod]
    simp_rw [hstep]
    apply mul_right_cancel₀ (show f 0 ≠ 0 from (monic_X_sub_C _).ne_zero)
    rw [← prod_range_succ', ← hper, ← prod_range_succ]
  obtain ⟨Q,hQ⟩ : ∃ Q : Polynomial (ZMod p),
      Q.map (algebraMap (ZMod p) (BWField p)) = P := by
    rw [← mem_lifts, lifts_iff_coeff_lifts]
    intro n
    have hc := congrArg (fun T => Polynomial.coeff T n) hfix
    simp only [coeff_map, frobenius_def] at hc
    rw [show algebraMap (ZMod p) (BWField p) = primeInclusion (BWField p) p
      from Subsingleton.elim _ _]
    exact primeInclusion_of_fixed hc
  refine ⟨Q, ?_, ?_, ?_, hQ⟩
  · rw [← monic_map_iff (f := algebraMap (ZMod p) (BWField p)), hQ]
    exact monic_prod_X_sub_C (fun i => x ^ (p ^ i)) (range m)
  · rw [← natDegree_map (algebraMap (ZMod p) (BWField p)), hQ]
    unfold P
    rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _))]
    simp only [f, natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
  · apply minpoly.dvd
    rw [← eval_map_algebraMap, hQ]
    unfold P
    rw [eval_prod]
    exact prod_eq_zero (mem_range.mpr hm) (by simp [f])

theorem bw_minimalPeriod (x : BWField p) :
    minimalPeriod (frobenius (BWField p) p) x = (minpoly (ZMod p) x).natDegree := by
  have hi := bw_integral p x
  have h := bw_degree_period p x
  have hp := h.minimalPeriod_pos (minpoly.natDegree_pos hi)
  have hh := iterate_minimalPeriod (f := (frobenius (BWField p) p)) (x := x)
  rw [iterate_frobenius] at hh
  obtain ⟨Q, hq, hdeg, hdvd, _⟩ := bw_orbit_dvd p x hp hh
  exact le_antisymm (h.minimalPeriod_le (minpoly.natDegree_pos hi))
    ((natDegree_le_of_dvd hdvd hq.ne_zero).trans_eq hdeg)

theorem bw_fixed_iff_dvd {m : ℕ} (hm : 0 < m) (x : BWField p) :
    x ∈ bwFixed p m ↔ (minpoly (ZMod p) x).natDegree ∣ m := by
  rw [mem_bwFixed p hm, ← bw_minimalPeriod, ← isPeriodicPt_iff_minimalPeriod_dvd,
    ← iterate_frobenius]
  rfl

/-- One full Frobenius orbit gives every root of the minimal polynomial once. -/
private theorem bw_minpoly_roots (x : BWField p) :
    (minpoly (ZMod p) x).aroots (BWField p) =
      ((range (minpoly (ZMod p) x).natDegree).image (fun i => x ^ (p ^ i))).val := by
  let d := (minpoly (ZMod p) x).natDegree
  have hi := bw_integral p x
  have hret : x ^ (p ^ d) = x := by
    rw [← iterate_frobenius]
    exact bw_degree_period p x
  obtain ⟨Q, hq, hdeg, hdvd, hmap⟩ := bw_orbit_dvd p x (minpoly.natDegree_pos hi) hret
  have he := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hq hdvd hdeg.le
  rw [he] at hmap
  have hinj : Set.InjOn (fun i : ℕ => x ^ (p ^ i)) (range d) := by
    intro i h j h' e
    have h₁ : i < minimalPeriod (frobenius (BWField p) p) x := by
      rw [bw_minimalPeriod]
      exact mem_range.mp h
    have h₂ : j < minimalPeriod (frobenius (BWField p) p) x := by
      rw [bw_minimalPeriod]
      exact mem_range.mp h'
    apply (iterate_eq_iterate_iff_of_lt_minimalPeriod h₁ h₂).mp
    rw [iterate_frobenius, iterate_frobenius]
    exact e
  rw [aroots_def, hmap, ← roots_prod_X_sub_C, prod_image hinj]

private theorem bw_minpoly_weight (w : BWField p → ℂ) (x : BWField p) :
    bwWeight p w (minpoly (ZMod p) x) =
      ∏ i ∈ range (minpoly (ZMod p) x).natDegree, w (x ^ (p ^ i)) := by
  rw [bwWeight, bw_minpoly_roots, ← prod_eq_multiset_prod, prod_image]
  intro i hi j hj he
  apply (iterate_eq_iterate_iff_of_lt_minimalPeriod
    (f := (frobenius (BWField p) p)) (x := x)
    ((mem_range.mp hi).trans_eq (bw_minimalPeriod p x).symm)
    ((mem_range.mp hj).trans_eq (bw_minimalPeriod p x).symm)).mp
  rw [iterate_frobenius, iterate_frobenius]
  exact he

private theorem bw_weight_mul (w : BWField p → ℂ) {M Q : Polynomial (ZMod p)}
    (hm : M ≠ 0) (hq : Q ≠ 0) :
    bwWeight p w (M * Q) = bwWeight p w M * bwWeight p w Q := by
  rw [bwWeight, aroots_mul (mul_ne_zero hm hq), Multiset.map_add, Multiset.prod_add]
  rfl

private theorem bw_weight_orbit_pow (w : BWField p → ℂ) (x : BWField p) (k : ℕ) :
    bwWeight p w (minpoly (ZMod p) x ^ k) =
      ∏ i ∈ range (k * (minpoly (ZMod p) x).natDegree), w (x ^ (p ^ i)) := by
  rw [bwWeight, aroots_pow, Multiset.map_nsmul, Multiset.prod_nsmul]
  change bwWeight p w (minpoly (ZMod p) x) ^ k = _
  let d := (minpoly (ZMod p) x).natDegree
  have hret : x ^ (p ^ d) = x := by
    rw [← iterate_frobenius]
    exact bw_degree_period p x
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, Nat.succ_mul, add_comm, prod_range_add, bw_minpoly_weight]
    refine congrArg _ (prod_congr rfl fun i _ => ?_)
    rw [pow_add, pow_mul, hret]

private theorem bw_minpoly_pow_dvd {M : Polynomial (ZMod p)} (hm : M ≠ 0)
    (x : BWField p) (k : ℕ) :
    minpoly (ZMod p) x ^ k ∣ M ↔ k ≤ (M.aroots (BWField p)).count x := by
  have hmon := minpoly.monic (bw_integral p x)
  have h1 : ((minpoly (ZMod p) x).aroots (BWField p)).count x = 1 := by
    apply Multiset.count_eq_one_of_mem _ (mem_aroots.mpr ⟨hmon.ne_zero, minpoly.aeval _ _⟩)
    rw [bw_minpoly_roots]
    exact Finset.nodup _
  induction k generalizing M with
  | zero => simp
  | succ k ih =>
    constructor
    · rintro ⟨Q, he⟩
      rw [he] at hm ⊢
      rw [aroots_mul hm, Multiset.count_add, aroots_pow, Multiset.count_nsmul, h1, mul_one]
      exact Nat.le_add_right _ _
    · intro h
      have hx : x ∈ M.aroots (BWField p) :=
        Multiset.count_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) h)
      obtain ⟨Q, he⟩ := minpoly.dvd (ZMod p) x (mem_aroots.mp hx).2
      rw [he] at hm h ⊢
      rw [aroots_mul hm, Multiset.count_add, h1] at h
      have hq : Q ≠ 0 := right_ne_zero_of_mul hm
      rw [pow_succ']
      exact mul_dvd_mul_left _ ((ih hq).mpr (by omega))

/-- Remove the power of the minimal polynomial corresponding to one return
time. Multiplying back gives a bijection, including when the weight vanishes. -/
private theorem bw_return_sum (w : BWField p → ℂ) {n i : ℕ} (hi : i ∈ range (n + 1))
    (x : BWField p) (hx : x ∈ bwFixed p (i + 1)) :
    bwCoeff p w (n - i) * (∏ j ∈ range (i+1), w (x ^ (p ^ j))) =
      ∑ M ∈ bwMonics p (n+1),
        if (i+1) / (minpoly (ZMod p) x).natDegree ≤ (M.aroots (BWField p)).count x
        then bwWeight p w M else 0 := by
  let k := (i+1) / (minpoly (ZMod p) x).natDegree
  let Q := minpoly (ZMod p) x ^ k
  have hq : Q.Monic := (minpoly.monic (bw_integral p x)).pow k
  have he : k * (minpoly (ZMod p) x).natDegree = i+1 :=
    Nat.div_mul_cancel ((bw_fixed_iff_dvd p (Nat.succ_pos i) x).mp hx)
  have hd : Q.natDegree = i+1 := (natDegree_pow _ _).trans he
  have hw := bw_weight_orbit_pow p w x k
  rw [he] at hw
  have hii := mem_range.mp hi
  rw [bwCoeff, ← hw, sum_mul, ← sum_filter]
  refine sum_bij (fun M _ => Q * M) ?_ ?_ ?_ ?_
  · intro M hm
    obtain ⟨hm, hdeg⟩ := (mem_bwMonics p).mp hm
    have hmon := hq.mul hm
    refine mem_filter.mpr ⟨(mem_bwMonics p).mpr ⟨hmon, ?_⟩,
      (bw_minpoly_pow_dvd p hmon.ne_zero x k).mp (dvd_mul_right _ _)⟩
    rw [natDegree_mul hq.ne_zero hm.ne_zero, hd, hdeg]
    omega
  · intro M _ N _ h
    exact mul_left_cancel₀ hq.ne_zero h
  · intro M hm
    obtain ⟨hm, hc⟩ := mem_filter.mp hm
    obtain ⟨hm, hdeg⟩ := (mem_bwMonics p).mp hm
    obtain ⟨R, hr⟩ : Q ∣ M := (bw_minpoly_pow_dvd p hm.ne_zero x k).mpr hc
    rw [hr] at hm hdeg
    have hrmon : R.Monic := by
      rw [Monic.def, leadingCoeff_mul, hq.leadingCoeff, one_mul] at hm
      exact hm
    rw [natDegree_mul hq.ne_zero hrmon.ne_zero, hd] at hdeg
    exact ⟨R, (mem_bwMonics p).mpr ⟨hrmon, by omega⟩, hr.symm⟩
  · intro M hm
    rw [bw_weight_mul p w hq.ne_zero ((mem_bwMonics p).mp hm).1.ne_zero, mul_comm]

private theorem bw_return_count {N r d : ℕ} (hd : 0 < d) (hr : r * d ≤ N) :
    ((range N).filter fun i => d ∣ i+1 ∧ (i+1) / d ≤ r).card = r := by
  trans (range r).card
  · symm
    refine card_bij (fun j _ => (j+1)*d-1) ?_ ?_ ?_
    · intro j hj
      have h₁ : 0 < (j+1)*d := Nat.mul_pos (Nat.succ_pos j) hd
      have h₂ : j+1 ≤ r := mem_range.mp hj
      have h₃ := (Nat.mul_le_mul_right d h₂).trans hr
      dsimp only
      rw [mem_filter, mem_range, Nat.sub_add_cancel h₁, Nat.mul_div_cancel _ hd]
      exact ⟨by omega, dvd_mul_left _ _, h₂⟩
    · intro j _ k _ he
      dsimp only at he
      have h₁ : 0 < (j+1)*d := Nat.mul_pos (Nat.succ_pos j) hd
      have h₂ : 0 < (k+1)*d := Nat.mul_pos (Nat.succ_pos k) hd
      exact Nat.succ.inj (Nat.mul_right_cancel hd (show (j+1)*d = (k+1)*d by omega))
    · intro i hi
      obtain ⟨_, hdvd, hq⟩ := mem_filter.mp hi
      have h₁ : 0 < (i+1)/d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos i) hdvd) hd
      refine ⟨(i+1)/d - 1, mem_range.mpr (by omega), ?_⟩
      dsimp only
      rw [Nat.sub_add_cancel h₁, Nat.div_mul_cancel hdvd, Nat.add_sub_cancel]
  · exact card_range _

private theorem bw_root_count {N : ℕ} {M : Polynomial (ZMod p)} (hm : M ∈ bwMonics p N)
    (x : BWField p) :
    ((range N).filter fun i => x ∈ bwFixed p (i+1) ∧
      (i+1) / (minpoly (ZMod p) x).natDegree ≤ (M.aroots (BWField p)).count x).card =
        (M.aroots (BWField p)).count x := by
  obtain ⟨hmon, hdeg⟩ := (mem_bwMonics p).mp hm
  let r := (M.aroots (BWField p)).count x
  have hdvd := (bw_minpoly_pow_dvd p hmon.ne_zero x r).mpr le_rfl
  have h := natDegree_le_of_dvd hdvd hmon.ne_zero
  rw [natDegree_pow, hdeg] at h
  simp_rw [bw_fixed_iff_dvd p (Nat.succ_pos _)]
  exact bw_return_count (minpoly.natDegree_pos (bw_integral p x)) h

/-- A finite ambient set for every marking at degree N. -/
private def bw_marks (N : ℕ) : Finset (BWField p) :=
  (range N).biUnion fun i => bwFixed p (i+1)

private theorem bw_marks_contain_roots {N : ℕ} {M : Polynomial (ZMod p)}
    (hm : M ∈ bwMonics p N) (x : BWField p) (hx : x ∈ M.aroots (BWField p)) :
    x ∈ bw_marks p N := by
  have hd := minpoly.natDegree_pos (bw_integral p x)
  obtain ⟨hm, he⟩ := (mem_bwMonics p).mp hm
  have hle := (natDegree_le_of_dvd (minpoly.dvd (ZMod p) x (mem_aroots.mp hx).2)
    hm.ne_zero).trans_eq he
  refine mem_biUnion.mpr ⟨(minpoly (ZMod p) x).natDegree - 1, mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel hd, bw_fixed_iff_dvd p hd]

private def bw_mark_term (w : BWField p → ℂ) (M : Polynomial (ZMod p))
    (x : BWField p) (i : ℕ) : ℂ :=
  if x ∈ bwFixed p (i+1) ∧
    (i+1) / (minpoly (ZMod p) x).natDegree ≤ (M.aroots (BWField p)).count x
  then bwWeight p w M else 0

/-- For a fixed return time i+1, first sum over x, then remove its
corresponding minimal-polynomial power. -/
private theorem bw_return_total (w : BWField p → ℂ) {n i : ℕ} (hi : i ∈ range (n+1)) :
    bwCoeff p w (n-i) * bwSum p w (i+1) =
      ∑ M ∈ bwMonics p (n+1), ∑ x ∈ bw_marks p (n+1), bw_mark_term p w M x i := by
  rw [bwSum, mul_sum, sum_comm]
  have hsub : bwFixed p (i+1) ⊆ bw_marks p (n+1) :=
    fun x hx => mem_biUnion.mpr ⟨i, hi, hx⟩
  refine Eq.trans ?_ (sum_subset hsub ?_)
  · refine sum_congr rfl fun x hx => ?_
    rw [bw_return_sum p w hi x hx]
    simp only [bw_mark_term, hx, true_and]
  · intro x _ hx
    simp only [bw_mark_term, hx, false_and, if_false, sum_const_zero]

/-- For a fixed M, the total number of markings is its degree, with
the weight of M unchanged for each marking. -/
private theorem bw_polynomial_total (w : BWField p → ℂ) {N : ℕ}
    {M : Polynomial (ZMod p)} (hm : M ∈ bwMonics p N) :
    (∑ x ∈ bw_marks p N, ∑ i ∈ range N, bw_mark_term p w M x i) =
      (N : ℂ) * bwWeight p w M := by
  have hc : (∑ x ∈ bw_marks p N, (M.aroots (BWField p)).count x) = N := by
    rw [Multiset.sum_count_eq_card (bw_marks_contain_roots p hm), aroots_def,
      ← natDegree_eq_card_roots (IsAlgClosed.splits_codomain M)]
    exact ((mem_bwMonics p).mp hm).2
  calc
    _ = ∑ x ∈ bw_marks p N, ((M.aroots (BWField p)).count x : ℂ) * bwWeight p w M := by
      refine sum_congr rfl fun x _ => ?_
      unfold bw_mark_term
      rw [← sum_filter, sum_const, nsmul_eq_mul, bw_root_count p hm]
    _ = _ := by rw [← sum_mul, ← Nat.cast_sum, hc]

/-- Euler recurrence for the coefficients and the sums over Frobenius-fixed
points. No invariance or nonvanishing of the weight is required. -/
theorem bw_recurrence (w : BWField p → ℂ) (n : ℕ) :
    (n+1 : ℂ) * bwCoeff p w (n+1) =
      ∑ i ∈ range (n+1), bwCoeff p w (n-i) * bwSum p w (i+1) := by
  symm
  calc
    _ = ∑ i ∈ range (n+1), ∑ M ∈ bwMonics p (n+1), ∑ x ∈ bw_marks p (n+1),
        bw_mark_term p w M x i := sum_congr rfl fun _ hi => bw_return_total p w hi
    _ = ∑ M ∈ bwMonics p (n+1), ((n+1 : ℕ) : ℂ) * bwWeight p w M := by
      rw [sum_comm]
      refine sum_congr rfl fun M hm => ?_
      rw [sum_comm]
      exact bw_polynomial_total p w hm
    _ = _ := by rw [← mul_sum, Nat.cast_add_one, bwCoeff]

end PrimeFactors
