import PrimeFactors.PeriodCount

/-! Uniform treatment of repeated prime factors. We keep the factor ρ(p)
in the error and count only exponents that can actually occur. -/
noncomputable section
namespace PrimeFactors
open Filter Topology Real Finset

/-- The geometric series tail costs at most 1/p after multiplying by log p. -/
theorem power_tail {p : ℝ} (hp : 1 < p) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Icc 2 K, log p / p^k ≤ 1 / p := by
  have hp0 := zero_lt_one.trans hp
  suffices (∑ k ∈ Icc 2 K, log p / p^k) + 1 / p^K ≤ 1 / p by
    exact (le_add_of_nonneg_right (by positivity)).trans this
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h : log p / p^(k+1) + 1 / p^(k+1) ≤ 1 / p^k := by
      rw [← add_div, pow_succ, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        mul_comm (p^k)]
      exact mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos hp0]) (by positivity)
    rw [sum_Icc_succ_top (by omega : 2 ≤ k+1)]
    linarith only [ih,h]

/-- An exponent contributing a nonzero count satisfies k log p ≤ H. -/
theorem active_exponents {F : Polynomial ℤ} {p K : ℕ} {X H : ℝ}
    (hp : p.Prime) (hH : 0 ≤ H)
    (hg : ∀ n ∈ window X, 0 < value F n ∧ log (value F n) ≤ H) :
    ((Icc 2 K).filter (fun k => hits F (p^k) X ≠ 0)).card * log (p : ℝ) ≤ H := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hl := log_pos hp1
  have hsub : (Icc 2 K).filter (fun k => hits F (p^k) X ≠ 0) ⊆
      Icc 1 ⌊H / log p⌋₊ := by
    intro k hk
    obtain ⟨hk,hh⟩ := mem_filter.mp hk
    have he : ((window X).filter (fun n => p^k ∣ value F n)).Nonempty :=
      card_pos.mp (Nat.pos_of_ne_zero fun h => hh (by simp [hits,h]))
    obtain ⟨n, hn⟩ := he
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨hpos,hu⟩ := hg n hn
    refine mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hk).1,
      Nat.le_floor ((le_div_iff₀ hl).mpr ?_)⟩
    rw [← log_pow]
    exact (log_le_log (by positivity) (by exact_mod_cast Nat.le_of_dvd hpos hd)).trans hu
  have hc := card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (le_div_iff₀ hl).mp ((Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity)))

theorem extra_powers {F : Polynomial ℤ} {p K : ℕ} {A X H : ℝ}
    (hp : p.Prime) (hx : 1 < X) (hK : 1 ≤ K) (hH : 0 ≤ H) (hA : 0 < A)
    (hlift : ∀ k : ℕ, 1 ≤ k → (rho F (p^k) : ℝ) ≤ A * (rho F p : ℝ))
    (hg : ∀ n ∈ window X, 0 < value F n ∧ log (value F n) ≤ H) :
    (∑ k ∈ Icc 2 K, hits F (p^k) X * log p) ≤
      A * X * rootWeight F p + 3 * A * (rho F p : ℝ) * H := by
  let T := (Icc 2 K).filter (fun k => hits F (p^k) X ≠ 0)
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hx0 := zero_lt_one.trans hx
  have hlog := log_pos hp1
  have hsub : T ⊆ Icc 2 K := filter_subset _ _
  have htrunc : (∑ k ∈ T, hits F (p^k) X * log p) =
      (∑ k ∈ Icc 2 K, hits F (p^k) X * log p) := by
    refine sum_subset hsub fun k hk hn => ?_
    have hz : hits F (p^k) X = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hk,h⟩)
    rw [hz, zero_mul]
  have htail : (∑ k ∈ T, log p / (p : ℝ)^k) ≤ 1 / (p : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)).trans (power_tail hp1 hK)
  rw [← htrunc]
  calc
    _ ≤ ∑ k ∈ T, (A * X * rho F p * (log p / (p : ℝ)^k) +
        3 * A * rho F p * log p) := by
      refine sum_le_sum fun k hk => ?_
      have hr := hlift k ((show 1 ≤ 2 by decide).trans (mem_Icc.mp (hsub hk)).1)
      have hb := (abs_le.mp (hits_bound F (p^k) X (pow_pos hp.pos _) hx)).2
      rw [Nat.cast_pow] at hb
      have ht := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hx0.le)
        (show 0 ≤ (p : ℝ)^k by positivity)
      have h : hits F (p^k) X ≤ X * (A * (rho F p : ℝ)) / (p : ℝ)^k +
          3 * (A * (rho F p : ℝ)) := by linarith only [hb,ht,hr]
      refine (mul_le_mul_of_nonneg_right h hlog.le).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      apply add_le_add
      · refine (mul_le_mul_of_nonneg_left htail (by positivity :
          0 ≤ A * X * (rho F p : ℝ))).trans_eq ?_
        unfold rootWeight
        ring
      · have hc : (T.card : ℝ) * log p ≤ H := active_exponents hp hH hg
        exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hc
          (show 0 ≤ 3 * A * (rho F p : ℝ) by positivity))


theorem prime_error {F : Polynomial ℤ} {p K : ℕ} {A X H : ℝ}
    (hp : p.Prime) (hx : 1 < X) (hK : 1 ≤ K) (hH : log p ≤ H) (hA : 0 < A)
    (hlift : ∀ k : ℕ, 1 ≤ k → (rho F (p^k) : ℝ) ≤ A * (rho F p : ℝ))
    (hg : ∀ n ∈ window X, 0 < value F n ∧ log (value F n) ≤ H) :
    |(∑ k ∈ Icc 1 K, hits F (p^k) X * log p) - X * (rootWeight F p * log p)| ≤
      A * X * rootWeight F p + (3 + 3 * A) * H * (rho F p : ℝ) := by
  have hlog := log_natCast_nonneg p
  have hh := extra_powers hp hx hK (hlog.trans hH) hA hlift hg
  have hi : Icc 1 K = insert 1 (Icc 2 K) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  rw [hi, sum_insert (by simp), pow_one]
  have he : |hits F p X * log p - X * (rootWeight F p * log p)| ≤
      3 * (rho F p : ℝ) * H := by
    rw [rootWeight, ← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg hlog, ← mul_div_assoc]
    exact mul_le_mul (hits_bound F p X hp.pos hx) hH hlog (by positivity)
  have hn : 0 ≤ ∑ k ∈ Icc 2 K, hits F (p^k) X * log p :=
    sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) hlog
  rw [add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hn]
  linarith only [he,hh]

end PrimeFactors
