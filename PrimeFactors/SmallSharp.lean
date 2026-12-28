import PrimeFactors.Construct

/-!
# A linear remainder for the small-prime logarithmic mean

The prime-power tail keeps the factor log p / p² throughout. The
rounding error costs at most a constant times log X at each prime.
We sum it using the primorial bound and the elementary inequality
log X ≤ 2 log p + X/p².
-/

noncomputable section
namespace PrimeFactors
open Real Finset Filter

private theorem sharp_prime_count :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y : ℝ, 1 < y → ((primeThrough y).card : ℝ) * log y ≤ D * y := by
  let S := ∑' n : ℕ, 1 / (n : ℝ)^2
  have hs : 0 ≤ S := tsum_nonneg fun n => by positivity
  have hl : 0 ≤ log 4 := log_nonneg (by norm_num)
  refine ⟨2 * log 4 + S, by positivity, ?_⟩
  intro y hy
  have hy0 := zero_lt_one.trans hy
  have hlog : (∑ p ∈ primeThrough y, log p) ≤ log 4 * y := by
    have he : ∑ p ∈ primeThrough y, log p = log (primorial ⌊y⌋₊) := by
      rw [← log_prod _ _ (fun p hp =>
        (Nat.cast_pos.mpr ((mem_primeThrough hy0.le).mp hp).1.pos).ne')]
      simp only [primorial, primeThrough, Nat.cast_prod]
    rw [he]
    refine (log_le_log (Nat.cast_pos.mpr (primorial_pos _))
      (Nat.cast_le.mpr (primorial_le_4_pow _))).trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hy0.le) hl
  have hinv : (∑ p ∈ primeThrough y, 1 / (p : ℝ)^2) ≤ S :=
    (summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum _ (fun _ _ => by positivity)
  calc
    _ = ∑ _ ∈ primeThrough y, log y := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ primeThrough y, (2 * log p + (1 / (p : ℝ)^2) * y) := by
      refine sum_le_sum fun p hp => ?_
      have hp0 := Nat.cast_pos (α := ℝ) |>.mpr ((mem_primeThrough hy0.le).mp hp).1.pos
      have he := log_le_sub_one_of_pos (show 0 < y / (p : ℝ)^2 by positivity)
      rw [log_div hy0.ne' (by positivity), log_pow, Nat.cast_ofNat] at he
      rw [div_mul_eq_mul_div, one_mul]
      linarith only [he]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_mul, add_mul, mul_assoc 2]
      exact add_le_add (mul_le_mul_of_nonneg_left hlog (by norm_num))
        (mul_le_mul_of_nonneg_right hinv hy0.le)

private theorem sharp_power_tail {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ k ∈ Icc 2 K, log p / (p : ℝ)^k ≤ log p / (p : ℝ)^2 * 2 := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hlog := log_natCast_nonneg p
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_geometric_two_le (K+1-2))
    (by positivity : 0 ≤ log p / (p : ℝ)^2))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [pow_add, ← div_div, div_eq_mul_one_div (log p / (p : ℝ)^2), ← one_div_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2) _)
    (by positivity)

private theorem sharp_prime_error {F : Polynomial ℤ} {p K : ℕ} {R X H : ℝ}
    (hp : p.Prime) (hx : 1 < X) (hK : 1 ≤ K) (hH : log p ≤ H) (hR : 0 < R)
    (hrho : ∀ k : ℕ, 1 ≤ k → (rho F (p^k) : ℝ) ≤ R)
    (hg : ∀ n ∈ window X, 0 < value F n ∧ log (value F n) ≤ H) :
    |(∑ k ∈ Icc 1 K, hits F (p^k) X * log p) - X * (rootWeight F p * log p)| ≤
      2 * R * X * (log p / (p : ℝ)^2) + 6 * R * H := by
  let T := (Icc 2 K).filter (fun k => hits F (p^k) X ≠ 0)
  have hx0 := zero_lt_one.trans hx
  have hlog := log_natCast_nonneg p
  have hsub : T ⊆ Icc 2 K := filter_subset _ _
  have htail : (∑ k ∈ T, log p / (p : ℝ)^k) ≤ log p / (p : ℝ)^2 * 2 :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (sharp_power_tail hp K)
  have he : |hits F p X * log p - X * (rootWeight F p * log p)| ≤ 3 * R * H := by
    have hpR : (rho F p : ℝ) ≤ R := by simpa only [pow_one] using hrho 1 le_rfl
    rw [rootWeight, ← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg hlog, ← mul_div_assoc]
    exact mul_le_mul ((hits_bound F p X hp.pos hx).trans
      (mul_le_mul_of_nonneg_left hpR (by norm_num))) hH hlog (by positivity)
  have hhi : (∑ k ∈ Icc 2 K, hits F (p^k) X * log p) ≤
      2 * R * X * (log p / (p : ℝ)^2) + 3 * R * H := by
    have htrunc : ∑ k ∈ T, hits F (p^k) X * log p =
        ∑ k ∈ Icc 2 K, hits F (p^k) X * log p :=
      sum_filter_of_ne fun k _ h => left_ne_zero_of_mul h
    rw [← htrunc]
    calc
      _ ≤ ∑ k ∈ T, (R * X * (log p / (p : ℝ)^k) + 3 * R * log p) := by
        refine sum_le_sum fun k hk => ?_
        have hr := hrho k (le_trans (by decide : 1 ≤ 2) (mem_Icc.mp (hsub hk)).1)
        have hb := (abs_le.mp (hits_bound F (p^k) X (pow_pos hp.pos _) hx)).2
        rw [Nat.cast_pow] at hb
        have ht := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hx0.le)
          (show 0 ≤ (p : ℝ)^k by positivity)
        have h : hits F (p^k) X ≤ X * R / (p : ℝ)^k + 3 * R := by linarith only [hb,ht,hr]
        exact (mul_le_mul_of_nonneg_right h hlog).trans_eq (by ring)
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        apply add_le_add
        · exact (mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ R * X)).trans_eq (by ring)
        · have hc : (T.card : ℝ) * log p ≤ H := active_exponents hp (hlog.trans hH) hg
          exact le_trans (le_of_eq (by ring))
            (mul_le_mul_of_nonneg_left hc (show 0 ≤ 3 * R by positivity))
  have hi : Icc 1 K = insert 1 (Icc 2 K) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  have hn : 0 ≤ ∑ k ∈ Icc 2 K, hits F (p^k) X * log p :=
    sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) hlog
  rw [hi, sum_insert (by simp), pow_one, add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hn]
  linarith only [he,hhi]

/-- The prime-power contribution and rounding errors are O(X) without
a quantitative prime-root asymptotic. -/
theorem small_linear_error {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d)
    (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    (C : ℝ) (hC : 1 < C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ X : ℝ in atTop,
      |(∑ n ∈ window X, small (value F n) (C*X)) -
        X * (∑ p ∈ primeThrough (C*X), rootWeight F p * log p)| ≤ D * X := by
  obtain ⟨R,hR,hrho⟩ := rho_prime_power_bounded F hirr
  obtain ⟨D,hD,hcount⟩ := sharp_prime_count
  obtain ⟨S,hS,hsum⟩ := log_square_sum_bound
  obtain ⟨_,_,hgr⟩ := polynomial_growth F d hd hdeg
  have hc := zero_lt_one.trans hC
  refine ⟨2 * R * S + 6 * R * ((d : ℝ)+1) * D * C, by positivity, ?_⟩
  filter_upwards [hgr, eventually_ge_atTop C] with X hg hX
  have hx := hC.trans_le hX
  have hx0 := zero_lt_one.trans hx
  have hcx : X ≤ C*X := le_mul_of_one_le_left hx0.le hC.le
  have hl := log_pos hx
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (X^(d+1)) (show (1 : ℝ) < 2 by norm_num)
  have hk : 1 ≤ K := by
    by_contra! h
    rw [show K = 0 by omega, pow_zero] at hK
    exact (one_le_pow₀ hx.le).not_gt hK
  let H := ((d : ℝ)+1) * log X
  have hval (n : ℕ) (hn : n ∈ window X) :
      (0 < value F n ∧ value F n < 2^K) ∧ (0 < value F n ∧ log (value F n) ≤ H) := by
    obtain ⟨hn₁,hn₂⟩ := (mem_window hx0.le n).mp hn
    obtain ⟨h0,h1,_⟩ := hg n hn₁ hn₂
    have h : (value F n : ℝ) ≤ X^(d+1) := h1
    refine ⟨⟨h0,by exact_mod_cast h.trans_lt hK⟩, h0,?_⟩
    have he := log_le_log (Nat.cast_pos.mpr h0) h
    rw [log_pow, Nat.cast_succ] at he
    exact he
  have hprime (p : ℕ) (hp : p ∈ primeThrough (C*X)) :
      |(∑ k ∈ Icc 1 K, hits F (p^k) X * log p) - X * (rootWeight F p * log p)| ≤
        2 * R * X * (log p / (p : ℝ)^2) + 6 * R * H := by
    obtain ⟨hpp,hpb⟩ := (mem_primeThrough (by positivity)).mp hp
    refine sharp_prime_error hpp hx hk ?_ hR (hrho p hpp) (fun n hn => (hval n hn).2)
    have hpx := log_le_log (Nat.cast_pos.mpr hpp.pos) (hpb.trans
      (mul_le_mul_of_nonneg_right hX hx0.le))
    rw [log_mul hx0.ne' hx0.ne'] at hpx
    unfold H
    nlinarith
  have htot := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hprime)
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at htot
  rw [small_sum_eq F X (C*X) K (fun n hn => (hval n hn).1)]
  have hs := hsum (primeThrough (C*X)) (fun p hp =>
    ((mem_primeThrough (by positivity)).mp hp).1.pos)
  have hpi : ((primeThrough (C*X)).card : ℝ) * log X ≤ D * (C*X) :=
    (mul_le_mul_of_nonneg_left (log_le_log hx0 hcx) (Nat.cast_nonneg _)).trans
      (hcount _ (hx.trans_le hcx))
  refine htot.trans ?_
  calc
    _ ≤ 2 * R * X * S + 6 * R * ((d : ℝ) + 1) * (D * (C*X)) := by
      apply add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hpi
        (show 0 ≤ 6 * R * ((d : ℝ) + 1) by positivity))
      unfold H
      ring
    _ = _ := by ring

/-- The bounded remainder for the first logarithmic moment gives the
small-prime estimate of §4, with a linear error for fixed C. -/
theorem small_sharp {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hw : ∃ A : ℝ, 0 < A ∧ ∀ᶠ y : ℝ in atTop,
      |(∑ l ∈ primeThrough y, rootWeight F l * Real.log l) - Real.log y| ≤ A)
    (C : ℝ) (hC : 1 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop,
      |(∑ n ∈ window X, small (value F n) (C*X)) - X * Real.log X| ≤ A * X := by
  obtain ⟨A,hA,hm⟩ := hw
  obtain ⟨D,hD,he⟩ := small_linear_error hd hdeg hirr C hC
  have hc := zero_lt_one.trans hC
  have hl := log_pos hC
  have ht : Tendsto (fun x : ℝ => C*x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
  refine ⟨D + (A + log C), by positivity, ?_⟩
  filter_upwards [ht.eventually hm, he, eventually_gt_atTop (0 : ℝ)] with X hw' he' hx
  have hm' : |(∑ l ∈ primeThrough (C*X), rootWeight F l * log l) - log X| ≤ A + log C := by
    refine (abs_sub_le _ (log (C*X)) _).trans (add_le_add hw' ?_)
    rw [log_mul hc.ne' hx.ne', add_sub_cancel_right, abs_of_pos hl]
  rw [add_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add he' ?_)
  rw [← mul_sub, abs_mul, abs_of_pos hx, mul_comm (A + log C)]
  exact mul_le_mul_of_nonneg_left hm' hx.le

end PrimeFactors
