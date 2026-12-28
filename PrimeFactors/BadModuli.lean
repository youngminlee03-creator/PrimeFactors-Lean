import PrimeFactors.RightCount

/-!
# Exceptional right moduli

Fix a prime divisor q of Q.  Specifying (Q / q) mod q and the quotient
Q / q² recovers Q.  We count these choices before restoring the multiplicity
of roots.  The final union bound needs no estimate for the density of primes.
-/
noncomputable section
namespace PrimeFactors
open Finset Real

private theorem quotient_options {q : ℕ} {Y : ℝ} (hq : 0 < (q : ℝ))
    (hY : (q : ℝ) ^ 2 ≤ Y) :
    ((Iic ⌊2 * Y / (q : ℝ) ^ 2⌋₊).card : ℝ) ≤ 3 * Y / (q : ℝ) ^ 2 := by
  have hy := (sq_pos_of_pos hq).trans_le hY
  rw [Nat.card_Iic, Nat.cast_add_one]
  refine (add_le_add (Nat.floor_le (by positivity)) (show (1 : ℝ) ≤ Y / (q : ℝ) ^ 2 from
    (one_le_div (by positivity)).mpr hY)).trans_eq ?_
  ring

/-- Count the pairs (Q,r) for a fixed q and a prescribed set of exceptional
residues. Only the upper bound on Q and the multiplicity of roots are used. -/
private theorem fixed_factor_count {q : ℕ} {Y : ℝ} {s : Finset RootPair} {d : ℕ}
    {T : Finset ℕ} (hq : 0 < (q : ℝ)) (hY : (q : ℝ) ^ 2 ≤ Y)
    (hQ : ∀ i ∈ s, (i.1 : ℝ) ≤ 2 * Y)
    (hfib : ∀ Q : ℕ, (s.filter fun i => i.1 = Q).card ≤ d ^ width d)
    (ht : ∀ i ∈ s, q ∣ i.1 ∧ (i.1 / q) % q ∈ T) :
    (s.card : ℝ) ≤ (T.card : ℝ) * (3 * Y / (q : ℝ) ^ 2) * (d : ℝ) ^ width d := by
  let U := Iic ⌊2 * Y / (q : ℝ) ^ 2⌋₊
  let f (e : ℕ × ℕ) := q * (e.1 + q * e.2)
  let V := (T ×ˢ U).image f
  have hm (i : RootPair) (hi : i ∈ s) : i.1 ∈ V := by
    obtain ⟨hd, hr⟩ := ht i hi
    have hdiv : i.1 / q / q ∈ U := by
      apply mem_Iic.mpr
      apply Nat.le_floor
      rw [le_div_iff₀ (by positivity), Nat.div_div_eq_div_mul, sq, ← Nat.cast_mul,
        ← Nat.cast_mul]
      exact (Nat.cast_le.mpr (Nat.div_mul_le_self i.1 (q * q))).trans (hQ i hi)
    refine mem_image.mpr ⟨((i.1 / q) % q, i.1 / q / q), mem_product.mpr ⟨hr, hdiv⟩, ?_⟩
    change q * (i.1 / q % q + q * (i.1 / q / q)) = i.1
    rw [Nat.mod_add_div, Nat.mul_div_cancel' hd]
  have hc : s.card ≤ (T ×ˢ U).card * d ^ width d := by
    have he := sum_card_fiberwise_eq_card_filter s V Prod.fst
    rw [filter_true_of_mem hm] at he
    refine le_trans ?_ (Nat.mul_le_mul_right _ (show V.card ≤ (T ×ˢ U).card from card_image_le))
    rw [← he, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun Q _ => hfib Q)
  rw [card_product] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (quotient_options hq hY) (Nat.cast_nonneg _)) (by positivity)

/-- Summing over q costs at most B^0.52.  Each q contributes a factor
q^(0.75−2) ≤ B^(−0.6), leaving a saving of B^0.08. -/
theorem bad_moduli {B Y C : ℝ} {s : Finset RootPair} {d : ℕ} {Bad : RootPair → ℕ → Prop}
    (hB : 1 < B) (hY : B ^ (1.04 : ℝ) ≤ Y) (hC : 0 ≤ C)
    (hQ : ∀ i ∈ s, (i.1 : ℝ) ≤ 2 * Y)
    (hfib : ∀ Q : ℕ, (s.filter fun i => i.1 = Q).card ≤ d ^ width d)
    (cover : ∀ q : ℕ, ∃ T : Finset ℕ, (T.card : ℝ) ≤ C * (q : ℝ) ^ (0.75 : ℝ) ∧
      ∀ i ∈ s, q ∈ i.1.primeFactors → Bad i q → (i.1 / q) % q ∈ T)
    (hb : ∀ i ∈ s, ∃ q ∈ i.1.primeFactors, B ^ (0.48 : ℝ) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ B ^ (0.52 : ℝ) ∧ Bad i q) :
    (s.card : ℝ) ≤ 3 * C * (d : ℝ) ^ width d * Y / B ^ (0.08 : ℝ) := by
  classical
  have hB0 := zero_lt_one.trans hB
  have hY0 := (rpow_pos_of_pos hB0 _).trans_le hY
  let P := (Ioc 0 ⌊B ^ (0.52 : ℝ)⌋₊).filter fun q : ℕ => B ^ (0.48 : ℝ) ≤ (q : ℝ)
  let S (q : ℕ) := s.filter fun i => q ∈ i.1.primeFactors ∧ Bad i q
  let M := 3 * C * (d : ℝ) ^ width d * Y
  have hM : 0 ≤ M := by unfold M; positivity
  have hall : s ⊆ P.biUnion S := by
    intro i hi
    obtain ⟨q, hq, hlo, hhi, hbad⟩ := hb i hi
    exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.prime_of_mem_primeFactors hq).pos, Nat.le_floor hhi⟩, hlo⟩,
      mem_filter.mpr ⟨hi, hq, hbad⟩⟩
  have hP : (P.card : ℝ) ≤ B ^ (0.52 : ℝ) := by
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    rw [Nat.card_Ioc, Nat.sub_zero]
    exact Nat.floor_le (by positivity)
  have hfixed (q : ℕ) (hq : q ∈ P) :
      ((S q).card : ℝ) ≤ M * B ^ (-(0.6 : ℝ)) := by
    obtain ⟨hq', hlo⟩ := mem_filter.mp hq
    obtain ⟨hp, hu⟩ := mem_Ioc.mp hq'
    have hp' : 0 < (q : ℝ) := Nat.cast_pos.mpr hp
    have hu' := (Nat.cast_le (α := ℝ) |>.mpr hu).trans
      (Nat.floor_le (by positivity : 0 ≤ B ^ (0.52 : ℝ)))
    have hsq : (q : ℝ) ^ 2 ≤ Y := by
      refine (pow_le_pow_left₀ hp'.le hu' 2).trans (le_trans ?_ hY)
      rw [← rpow_mul_natCast hB0.le]
      norm_num
    obtain ⟨T, ht, hm⟩ := cover q
    have hs (i : RootPair) (hi : i ∈ S q) := (mem_filter.mp hi).1
    have hmul (i : RootPair) (hi : i ∈ S q) : q ∣ i.1 ∧ i.1 / q % q ∈ T := by
      obtain ⟨hi', hq'', hbad⟩ := mem_filter.mp hi
      exact ⟨(Nat.mem_primeFactors.mp hq'').2.1, hm _ hi' hq'' hbad⟩
    have hf (Q : ℕ) : ((S q).filter fun i => i.1 = Q).card ≤ d ^ width d := by
      refine le_trans (card_le_card ?_) (hfib Q)
      exact filter_subset_filter _ (show S q ⊆ s from filter_subset _ _)
    calc
      _ ≤ (T.card : ℝ) * (3 * Y / (q : ℝ) ^ 2) * (d : ℝ) ^ width d :=
        fixed_factor_count hp' hsq (fun i hi => hQ _ (hs i hi)) hf hmul
      _ ≤ C * (q : ℝ) ^ (0.75 : ℝ) * (3 * Y / (q : ℝ) ^ 2) * (d : ℝ) ^ width d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity)
      _ = M * (q : ℝ) ^ ((0.75 : ℝ) - 2) := by
        rw [rpow_sub hp', rpow_two]
        unfold M
        ring
      _ ≤ M * (B ^ (0.48 : ℝ)) ^ ((0.75 : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_nonpos (by positivity) hlo (by norm_num)) hM
      _ = _ := by
        rw [← rpow_mul hB0.le]
        norm_num
  calc
    _ ≤ ((∑ q ∈ P, (S q).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hall).trans card_biUnion_le)
    _ ≤ ∑ _q ∈ P, M * B ^ (-(0.6 : ℝ)) := by
      rw [Nat.cast_sum]
      exact sum_le_sum hfixed
    _ = P.card * (M * B ^ (-(0.6 : ℝ))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ B ^ (0.52 : ℝ) * (M * B ^ (-(0.6 : ℝ))) :=
      mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← rpow_add hB0, show (0.52 : ℝ) + -0.6 = -0.08 by norm_num,
        rpow_neg hB0.le, ← div_eq_mul_inv]

end PrimeFactors
