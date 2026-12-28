import PrimeFactors.Mass

/-!
# Averaged multiplicative differencing

Retain the sum over all positive shifts at each Cauchy–Schwarz step.
The shifts are distinct modulo the distinguished period by coprimality,
so the terminal contribution is bounded by the mass over nonzero residues.
-/

noncomputable section
namespace PrimeFactors
open Finset
open scoped ComplexConjugate

private lemma sum_le_of_inj {s t : Finset ℕ} (f : ℕ → ℝ) (g : ℕ → ℕ)
    (hf : ∀ n, 0 ≤ f n) (hm : ∀ n ∈ s, g n ∈ t) (hi : Set.InjOn g ↑s) :
    ∑ n ∈ s, f (g n) ≤ ∑ n ∈ t, f n := by
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hm) (fun _ _ _ => hf _)

/-- For fixed b, each positive difference appears at most twice. -/
private lemma pair_row_average {H q b : ℕ} {L R : ℤ} {V : ℤ → ℂ}
    (hv : ∀ t, ‖V t‖ ≤ 1) (hb : b ∈ range H) :
    (∑ c ∈ range H, ‖∑ t ∈ extended L R q H,
      shifted (Icc L R) V q t b * conj (shifted (Icc L R) V q t c)‖) ≤
      ((Icc L R).card : ℝ) + 2 * ∑ a ∈ Icc 1 H, ‖overlap (Icc L R) V ((a : ℤ) * q)‖ := by
  let f := fun a : ℕ => ‖overlap (Icc L R) V ((a : ℤ) * q)‖
  have hf (n : ℕ) : 0 ≤ f n := norm_nonneg _
  have hb' := mem_range.mp hb
  have hl : (∑ c ∈ range H, if c < b then f (b-c) else 0) ≤ ∑ a ∈ Icc 1 H, f a := by
    rw [← sum_filter]
    apply sum_le_of_inj f (fun c => b-c) hf
    · simp only [mem_filter, mem_range, mem_Icc]; omega
    · intro x hx y hy h
      simp only [mem_coe, mem_filter, mem_range] at hx hy h
      omega
  have hr : (∑ c ∈ range H, if b < c then f (c-b) else 0) ≤ ∑ a ∈ Icc 1 H, f a := by
    rw [← sum_filter]
    apply sum_le_of_inj f (fun c => c-b) hf
    · simp only [mem_filter, mem_range, mem_Icc]; omega
    · intro x hx y hy h
      simp only [mem_coe, mem_filter, mem_range] at hx hy h
      omega
  calc
    _ ≤ ∑ c ∈ range H, ((if b = c then ((Icc L R).card : ℝ) else 0) +
        (if c < b then f (b-c) else 0) + (if b < c then f (c-b) else 0)) := by
      refine sum_le_sum fun c hc => ?_
      have hc' := mem_range.mp hc
      rcases lt_trichotomy b c with h|h|h
      · rw [if_neg h.ne, if_neg h.not_gt, if_pos h, zero_add, zero_add, reverse_norm,
          pair_overlap V hb'.le h.le]
      · subst c
        simp only [if_pos, lt_irrefl, if_false, add_zero, pair_overlap V hb'.le le_rfl,
          Nat.sub_self, Nat.cast_zero, zero_mul]
        exact diagonal_bound _ hv
      · rw [if_neg h.ne', if_pos h, if_neg h.not_gt, zero_add, add_zero,
          pair_overlap V hc'.le h.le]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, if_pos hb, two_mul, ← add_assoc]
      exact add_le_add (add_le_add le_rfl hl) hr

/-- Normalized differencing with an average in place of a maximum. -/
theorem averaged_differencing {L R : ℤ} {q H : ℕ} {U V : ℤ → ℂ} {B : ℝ}
    (hB : 0 < B) (hH : 1 ≤ H) (hJ : ((Icc L R).card : ℝ) ≤ 5 * B)
    (hshift : (H : ℝ) * q ≤ B) (hu : ∀ t, ‖U t‖ ≤ 1) (hv : ∀ t, ‖V t‖ ≤ 1)
    (hper : Function.Periodic U (q : ℤ)) :
    (‖∑ t ∈ Icc L R, U t * V t‖ / B) ^ 2 ≤ 30 * (1 / (H : ℝ) +
      (∑ a ∈ Icc 1 H, ‖overlap (Icc L R) V ((a : ℤ) * q)‖ / B) / H) := by
  let J := Icc L R
  let S := extended L R q H
  let W := shifted J V q
  let T := ∑ a ∈ Icc 1 H, ‖overlap J V ((a : ℤ) * q)‖
  have hH' : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hT : 0 ≤ T := sum_nonneg fun _ _ => norm_nonneg _
  have he : (H : ℝ) ^ 2 * ‖∑ t ∈ J, U t * V t‖ ^ 2 =
      ‖∑ t ∈ S, U t * ∑ b ∈ range H, W t b‖ ^ 2 := by
    unfold S W J
    rw [← periodic_average V hper, norm_mul, Complex.norm_natCast, mul_pow]
  have hs : (S.card : ℝ) ≤ 6 * B := (extended_card L R q H).trans (by linarith)
  have hsum : ∑ t ∈ S, ‖∑ b ∈ range H, W t b‖ ^ 2 ≤ H * (5 * B + 2 * T) := by
    refine (square_expansion S H W).trans ?_
    calc
      _ ≤ ∑ _b ∈ range H, (5 * B + 2 * T) := sum_le_sum fun b hb =>
        (pair_row_average hv hb).trans (add_le_add hJ le_rfl)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have h : (H : ℝ) ^ 2 * ‖∑ t ∈ J, U t * V t‖ ^ 2 ≤ 6 * B * (H * (5 * B + 2 * T)) := by
    rw [he]
    exact (bounded_cauchy S U (fun t => ∑ b ∈ range H, W t b) hu).trans
      (mul_le_mul hs hsum (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  simp_rw [div_eq_mul_inv _ B]
  rw [← sum_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
  calc
    _ = ((H : ℝ) ^ 2 * ‖∑ t ∈ J, U t * V t‖ ^ 2) / ((H : ℝ) ^ 2 * B ^ 2) := by
      rw [mul_div_mul_left _ _ (pow_pos hH' 2).ne', div_pow]
    _ ≤ 6 * B * (H * (5 * B + 2 * T)) / ((H : ℝ) ^ 2 * B ^ 2) :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = 30 * (1 / (H : ℝ)) + 12 * (T / B / H) := by field_simp; ring
    _ ≤ 30 * (1 / (H : ℝ) + T / B / H) := by
      linarith only [show 0 ≤ T / B / H by positivity]

private lemma avg_square {H : ℕ} (hH : 1 ≤ H) (f : ℕ → ℝ) :
    ((∑ a ∈ Icc 1 H, f a) / (H : ℝ)) ^ 2 ≤ (∑ a ∈ Icc 1 H, f a ^ 2) / H := by
  have hH' : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hs : (∑ a ∈ Icc 1 H, f a) ^ 2 ≤ H * ∑ a ∈ Icc 1 H, f a ^ 2 := by
    simpa [Nat.card_Icc] using sum_mul_sq_le_sq_mul_sq (Icc 1 H) (fun _ => (1 : ℝ)) f
  rw [div_pow, div_le_iff₀ (by positivity), sq (H : ℝ), ← mul_assoc, div_mul_cancel₀ _ hH'.ne',
    mul_comm _ (H : ℝ)]
  exact hs

/-- Jensen for powers of two follows by repeated Cauchy–Schwarz. -/
private lemma avg_pow_two {H : ℕ} (hH : 1 ≤ H) (f : ℕ → ℝ) (k : ℕ) :
    ((∑ a ∈ Icc 1 H, f a) / (H : ℝ)) ^ (2 ^ k : ℕ) ≤
      (∑ a ∈ Icc 1 H, f a ^ (2 ^ k : ℕ)) / H := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ' (2 : ℕ) k, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (avg_square hH f) _).trans
      (ih fun a => f a ^ 2)

private lemma mulDiff_mod {p : ℕ} {W : ℤ → ℂ} (hp : Function.Periodic W (p : ℤ))
    (n : ℕ) : mulDiff (n : ℤ) W = mulDiff ((n % p : ℕ) : ℤ) W := by
  funext t
  have he : (n : ℤ) = ((n % p : ℕ) : ℤ) + ((n / p : ℕ) : ℤ) * p := by
    exact_mod_cast (Nat.mod_add_div' n p).symm
  rw [mulDiff, mulDiff, he, ← add_assoc, hp.nat_mul (n / p) _]

/-- Since H < p, the residues of aq for 1 ≤ a ≤ H are distinct and nonzero. -/
theorem shiftMass_restrict {p q H : ℕ} {W : ℤ → ℂ}
    (hH : H < p) (hcop : q.Coprime p) (hper : Function.Periodic W (p : ℤ)) (k : ℕ) :
    ∑ a ∈ Icc 1 H, shiftMass p k (mulDiff ((a : ℤ) * q) W) ≤ shiftMass p (k+1) W := by
  have hi (a b : ℕ) (ha : a < p) (hb : b < p)
      (he : (a * q) % p = (b * q) % p) : a = b :=
    (Nat.ModEq.cancel_right_of_coprime hcop.symm (show a*q ≡ b*q [MOD p] from he)).eq_of_lt_of_lt
      ha hb
  have hmod (a : ℕ) : mulDiff ((a : ℤ) * q) W = mulDiff ((a * q % p : ℕ) : ℤ) W := by
    rw [← Nat.cast_mul]
    exact mulDiff_mod hper _
  simp_rw [hmod]
  rw [shiftMass_succ]
  refine sum_le_of_inj (fun i => shiftMass p k (mulDiff (i : ℤ) W)) (fun a => a * q % p)
    (fun _ => shiftMass_nonneg _ _ _) ?_ ?_
  · intro a ha
    obtain ⟨ha, ha'⟩ := mem_Icc.mp ha
    have hpos : 0 < p := by omega
    refine mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun he => ?_, Nat.mod_lt _ hpos⟩
    exact (Nat.ne_of_gt ha) (hi a 0 (by omega) hpos (by simpa using he))
  · intro a ha b hb he
    exact hi a b ((mem_Icc.mp ha).2.trans_lt hH) ((mem_Icc.mp hb).2.trans_lt hH) he

private lemma aggregate_power {H p k : ℕ} {E S : ℝ} (hH : 1 ≤ H)
    (f m : ℕ → ℝ) (hs : ∑ a ∈ Icc 1 H, m a ≤ S)
    (hf : ∀ a ∈ Icc 1 H, f a ^ (2 ^ k : ℕ) ≤
      diffConstant k * (E + 5 * m a / ((p : ℝ) * H ^ k))) :
    ((∑ a ∈ Icc 1 H, f a) / (H : ℝ)) ^ (2 ^ k : ℕ) ≤
      diffConstant k * (E + 5 * S / ((p : ℝ) * H ^ (k + 1))) := by
  have hH' : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hC := zero_le_one.trans (diffConstant_ge_one k)
  refine (avg_pow_two hH f k).trans ((div_le_div_of_nonneg_right (sum_le_sum hf) hH'.le).trans ?_)
  rw [← mul_sum, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  simp_rw [div_eq_mul_inv (5 * m _) ((p : ℝ) * H ^ k)]
  rw [← sum_mul, ← mul_sum, ← div_eq_mul_inv, mul_div_assoc, add_div, mul_div_cancel_left₀ _ hH'.ne',
    div_div, pow_succ, mul_assoc (p : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity))) hC

private lemma avg_completion {L R : ℤ} {p : ℕ} {B : ℝ} {W : ℤ → ℂ} (hp : 0 < p)
    (hB : 0 < B) (hJ : ((Icc L R).card : ℝ) ≤ 5 * B)
    (hw : ∀ t, ‖W t‖ ≤ 1) (hper : Function.Periodic W (p : ℤ)) :
    ‖∑ t ∈ Icc L R, W t‖ / B ≤ (p : ℝ) / B + 5 * shiftMass p 0 W / p := by
  have h0 := shiftMass_nonneg p 0 W
  have hbound := completion_bound (L := L) (R := R) hp h0 hw hper (by rw [shiftMass_zero])
  calc
    _ ≤ ((5 * B) / p * shiftMass p 0 W + p) / B :=
      div_le_div_of_nonneg_right (hbound.trans
        (add_le_add (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hJ (by positivity)) h0) le_rfl)) hB.le
    _ = _ := by field_simp; ring

/-- Each period is removed by a differencing step. Only the average mass
of the terminal sums of W is needed. -/
theorem avg_iterated {L R : ℤ} {p H : ℕ} {B : ℝ} (P : List PeriodFactor) (W : ℤ → ℂ)
    (hB : 0 < B) (hH : 1 ≤ H) (hp : H < p) (hJ : ((Icc L R).card : ℝ) ≤ 5 * B)
    (hf : ValidFactors B H P) (hc : ∀ e ∈ P, e.1.Coprime p)
    (hw : ∀ t, ‖W t‖ ≤ 1) (hper : Function.Periodic W (p : ℤ)) :
    (‖∑ t ∈ Icc L R, withFactors P W t‖ / B) ^ (2 ^ P.length : ℕ) ≤
      diffConstant P.length * (1 / (H : ℝ) + ((p : ℝ) / B +
        5 * shiftMass p P.length W / ((p : ℝ) * H ^ P.length))) := by
  have hH' : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  generalize hk : P.length = k
  induction k generalizing R P W with
  | zero =>
    have he : P = [] := List.length_eq_zero_iff.mp hk
    subst P
    have h := avg_completion (by omega : 0 < p) hB hJ hw hper
    simpa [withFactors, diffConstant] using h.trans
      (le_add_of_nonneg_left (show 0 ≤ 1 / (H : ℝ) by positivity))
  | succ k ih =>
    cases P with
    | nil => simp at hk
    | cons e P =>
      have hk' : P.length = k := Nat.succ.inj hk
      have hf' : ValidFactors B H P := fun f h => hf f (List.mem_cons_of_mem _ h)
      obtain ⟨hs, hu, hperiod⟩ := hf e (by simp)
      have hcop := hc e (by simp)
      let F := withFactors P W
      let corr := fun a : ℕ => ‖overlap (Icc L R) F ((a : ℤ) * e.1)‖ / B
      let m := fun a : ℕ => shiftMass p k (mulDiff ((a : ℤ) * e.1) W)
      have hstep := averaged_differencing hB hH hJ hs hu (withFactors_bounded hf' hw) hperiod
      rw [withFactors_cons]
      have hmass := shiftMass_nonneg p (k + 1) W
      refine raise_step (k := k) (one_div_pos.mpr hH').le
        ((div_le_one hH').mpr (by exact_mod_cast hH)) (by positivity) hstep ?_
      rw [← add_assoc]
      refine aggregate_power hH corr m (shiftMass_restrict hp hcop hper k) ?_
      intro a _
      let v := (a : ℤ) * e.1
      have hv : 0 ≤ v := by unfold v; positivity
      have hsub : Icc L (R - v) ⊆ Icc L R := Icc_subset_Icc_right (by omega)
      have hsize := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)).trans hJ
      have hc' : ∀ f ∈ diffFactors v P, f.1.Coprime p := by
        intro f hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        exact hc g (List.mem_cons_of_mem _ hg)
      unfold corr F
      rw [overlap_eq_interval hv, diff_withFactors, add_assoc]
      exact ih (diffFactors v P) (mulDiff v W) hsize (diffFactors_valid hf' v) hc'
        (mulDiff_bounded hw v) (mulDiff_periodic hper v) (by simp [diffFactors, hk'])

end PrimeFactors
