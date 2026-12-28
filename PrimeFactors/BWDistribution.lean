import PrimeFactors.BWBase

/-!
# Trace fibres and growth of the rational character sums

The additive character sums to zero on the prime field. Subtracting
the common fibre bound therefore leaves one sign for all the coefficients.
The missing points are poles of B and contribute at most deg B.
-/

noncomputable section
namespace PrimeFactors
open Finset Polynomial
open scoped Classical

theorem bwFixed_card (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (bwFixed p (n+1)).card = p^(n+1) := by
  have hsep : (X ^ (p^(n+1)) - X : Polynomial (BWField p)).Separable := by
    rw [separable_def, map_sub, derivative_X_pow, derivative_X, Nat.cast_pow,
      CharP.cast_eq_zero (BWField p) p, zero_pow (by omega : n+1 ≠ 0), C_0, zero_mul, zero_sub]
    exact isCoprime_one_right.neg_right
  rw [bwFixed, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
    splits_iff_card_roots.mp (IsAlgClosed.splits _)]
  exact FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ (Nat.succ_ne_zero n)
    (Fact.out : p.Prime).one_lt

variable {p : ℕ} [Fact p.Prime]

theorem bw_aeval_frob (A : Polynomial (ZMod p)) (x : BWField p) (n : ℕ) :
    aeval (x ^ (p^n)) A = (aeval x A) ^ (p^n) := by
  let σ := iterateFrobenius (BWField p) p n
  let j := algebraMap (ZMod p) (BWField p)
  let f : BWField p →ₐ[ZMod p] BWField p :=
    { σ with commutes' := fun a => DFunLike.congr_fun (Subsingleton.elim (σ.comp j) j) a }
  exact aeval_algHom_apply f x A

private theorem bw_sum_prime_field {χ : BWField p → ℂ} (hχ : PrimeCharacter χ) :
    ∑ c ∈ bwFixed p 1, χ c = 0 := by
  let j := primeInclusion (BWField p) p
  have hm (z : ZMod p) : j z ∈ bwFixed p 1 := by
    rw [mem_bwFixed p (by decide), pow_one, ← map_pow, ZMod.pow_card]
  have he : univ.image j = bwFixed p 1 := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr (fun z _ => hm z)) ?_
    rw [card_image_of_injective _ j.injective, card_univ, ZMod.card, bwFixed_card p 0, pow_one]
  rw [← he, sum_image j.injective.injOn]
  exact (hχ.restrict (p := p)).sum_zero

private theorem bw_trace_mem {n : ℕ} {y : BWField p} (hy : y^(p^(n+1)) = y) :
    (∑ i ∈ range (n+1), y ^ (p^i)) ∈ bwFixed p 1 := by
  let f := fun i : ℕ => y ^ (p^i)
  have hstep (i : ℕ) : frobenius (BWField p) p (f i) = f (i+1) := by
    rw [frobenius_def, show f i = y ^ (p^i) from rfl, ← pow_mul, ← pow_succ]
  have hper : f (n+1) = f 0 := by simp [f, hy]
  rw [mem_bwFixed p (by decide), pow_one, ← frobenius_def, map_sum]
  change (∑ i ∈ range (n+1), frobenius (BWField p) p (f i)) = ∑ i ∈ range (n+1), f i
  simp_rw [hstep]
  apply add_right_cancel (b := f 0)
  rw [← sum_range_succ', ← hper, ← sum_range_succ]

private theorem bw_sum_trace {χ : BWField p → ℂ} (hχ : PrimeCharacter χ)
    (A B : Polynomial (ZMod p)) (n : ℕ) :
    bwSum p (bwRational p χ A B) (n+1) =
      ∑ x ∈ bwFixed p (n+1) with aeval x B ≠ 0,
        χ (∑ i ∈ range (n+1), (aeval x A / aeval x B) ^ (p^i)) := by
  rw [bwSum, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : aeval x B = 0
  · rw [if_neg (not_not.mpr hx)]
    exact prod_eq_zero (mem_range.mpr (Nat.succ_pos n)) (by simp [bwRational, hx])
  rw [if_pos hx]
  have hfactor (i : ℕ) :
      bwRational p χ A B (x ^ (p^i)) = χ ((aeval x A / aeval x B) ^ (p^i)) := by
    rw [bwRational, bw_aeval_frob, bw_aeval_frob, if_neg (pow_ne_zero _ hx), div_pow]
  simp_rw [hfactor]
  have hsum (k : ℕ) (y : BWField p) :
      (∏ i ∈ range k, χ (y ^ (p^i))) = χ (∑ i ∈ range k, y ^ (p^i)) := by
    induction k with
    | zero => simp [hχ.zero]
    | succ k ih => rw [prod_range_succ, sum_range_succ, ih, hχ.add]
  exact hsum _ _

private theorem bw_fibre_bound {χ : BWField p → ℂ} (hχ : PrimeCharacter χ)
    (s : Finset (BWField p)) (f : BWField p → BWField p) (U : ℝ)
    (hf : ∀ x ∈ s, f x ∈ bwFixed p 1)
    (hu : ∀ c, ((s.filter fun x => f x = c).card : ℝ) ≤ U) :
    ‖∑ x ∈ s, χ (f x)‖ ≤ (p : ℝ) * U - s.card := by
  let w (c : BWField p) : ℝ := (s.filter fun x => f x = c).card
  have count : ∑ c ∈ bwFixed p 1, w c = (s.card : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one, w] using
      sum_fiberwise_of_maps_to hf (fun _ => (1 : ℝ))
  have he : (∑ x ∈ s, χ (f x)) = ∑ c ∈ bwFixed p 1, (w c : ℂ) * χ c := by
    rw [← sum_fiberwise_of_maps_to hf]
    refine sum_congr rfl fun c _ => ?_
    simp only [w, Complex.ofReal_natCast, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => congrArg χ (mem_filter.mp hx).2
  have he' : (∑ x ∈ s, χ (f x)) =
      -(∑ c ∈ bwFixed p 1, ((U - w c : ℝ) : ℂ) * χ c) := by
    simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum,
      bw_sum_prime_field hχ, mul_zero, zero_sub, neg_neg, he]
  rw [he', norm_neg]
  calc
    _ ≤ ∑ c ∈ bwFixed p 1, (U - w c) := by
      apply norm_sum_le_of_le
      intro c _
      rw [norm_mul, hχ.norm, mul_one, Complex.norm_of_nonneg (sub_nonneg.mpr (hu c))]
    _ = _ := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, count, bwFixed_card p 0, pow_one]

theorem bw_growth (p : ℕ) [Fact p.Prime] (χ : BWField p → ℂ) (hχ : PrimeCharacter χ)
    (A B : Polynomial (ZMod p)) (hb : B.Monic) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ (n : ℕ) (c : BWField p),
      (((bwFixed p (n+1)).filter fun x => aeval x B ≠ 0 ∧
        (∑ i ∈ Finset.range (n+1), (aeval x A / aeval x B) ^ (p^i)) = c).card : ℝ) ≤
        ((p^n : ℕ) : ℝ) + C * Real.sqrt (((p^n : ℕ) : ℝ) * p)) :
    ∃ D : ℝ, ∀ n : ℕ,
      ‖bwSum p (bwRational p χ A B) (n+1)‖ ≤ D * Real.sqrt ((p:ℝ)^(n+1)) := by
  refine ⟨(B.natDegree : ℝ) + p * |C|,?_⟩
  intro n
  let t := bwFixed p (n+1)
  let s := t.filter fun x => aeval x B ≠ 0
  let f := fun x : BWField p => ∑ i ∈ range (n+1), (aeval x A / aeval x B) ^ (p^i)
  have hf (x : BWField p) (hx : x ∈ s) : f x ∈ bwFixed p 1 := by
    apply bw_trace_mem
    have he := (mem_bwFixed p (Nat.succ_pos n)).mp (mem_filter.mp hx).1
    rw [div_pow, ← bw_aeval_frob, ← bw_aeval_frob, he]
  have hbad : (t \ s) ⊆ (B.aroots (BWField p)).toFinset := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    rw [Multiset.mem_toFinset, mem_aroots]
    exact ⟨hb.ne_zero, Classical.byContradiction (fun h => hx' (mem_filter.mpr ⟨hx,h⟩))⟩
  have hbad' : (t \ s).card ≤ B.natDegree := by
    refine (card_le_card hbad).trans ((Multiset.toFinset_card_le _).trans ?_)
    rw [aroots_def]
    exact (card_roots' _).trans_eq (natDegree_map _)
  have hc : (p : ℝ)^(n+1) ≤ (B.natDegree : ℝ) + s.card := by
    have hc' : t.card ≤ B.natDegree + s.card := by
      rw [← card_sdiff_add_card_eq_card (show s ⊆ t from filter_subset _ _)]
      exact Nat.add_le_add_right hbad' _
    unfold t at hc'
    rw [bwFixed_card] at hc'
    exact_mod_cast hc'
  have hp : 1 ≤ (p : ℝ) := Nat.one_le_cast.mpr (Fact.out : p.Prime).pos
  have hQ : 1 ≤ Real.sqrt ((p : ℝ)^(n+1)) := Real.one_le_sqrt.mpr (one_le_pow₀ hp)
  let U := (p : ℝ)^n + C * Real.sqrt ((p : ℝ)^(n+1))
  have hu (c : BWField p) : ((s.filter fun x => f x = c).card : ℝ) ≤ U := by
    simp only [s, t, f, filter_filter, U, pow_succ]
    simpa only [Nat.cast_pow] using hbound n c
  rw [bw_sum_trace hχ, abs_of_nonneg hC]
  refine (bw_fibre_bound hχ s f U hf hu).trans ?_
  have he : (p : ℝ) * (p : ℝ)^n = (p : ℝ)^(n+1) := (pow_succ' _ _).symm
  have hmiss := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) B.natDegree)
  unfold U
  rw [mul_add, he]
  linarith only [hc, hmiss]

end PrimeFactors
