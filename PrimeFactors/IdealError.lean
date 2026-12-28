import PrimeFactors.IdealFibres
import PrimeFactors.IdealLog
import PrimeFactors.LinearWeight

/-! Isolating first powers of degree-one prime ideals in the logarithm of
the product of all ideals up to a norm cutoff. -/
noncomputable section
namespace PrimeFactors
open NumberField Ideal Real Finset Filter Topology
open scoped Classical nonZeroDivisors

variable (K : Type) [Field K] [NumberField K]

variable {M x : ℝ} {L p : ℕ}

private theorem higher_prime_powers (hM : 1 ≤ M)
    (ha : ∀ t : ℝ, 0 ≤ t → idealA K t ≤ M*t)
    (hx : 0 ≤ x) {q : ℝ} (hq : 2 ≤ q) (L : ℕ) :
    ∑ k ∈ Ico 2 (L+1), idealA K (x / q^k) ≤ 2 * (M*x/q^2) := by
  have hq0 : 0 < q := by linarith
  have hM0 := zero_lt_one.trans_le hM
  rw [sum_Ico_eq_sum_range, mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_geometric_two_le (L+1-2))
    (by positivity : 0 ≤ M*x/q^2))
  rw [mul_sum]
  refine sum_le_sum fun i _ => (ha _ (by positivity)).trans ?_
  rw [pow_add, ← mul_div_assoc, ← div_div, div_eq_mul_one_div (M*x/q^2), ← one_div_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hq) _) (by positivity)

def primeLogError (x : ℝ) (L p : ℕ) (P : Ideal (𝓞 K)) : ℝ :=
  (∑ k ∈ Icc 1 L, log (absNorm P) * idealA K (x / (absNorm P : ℝ)^k)) -
    (if inertiaAt K p P = 1 then log p * idealA K (x/p) else 0)

theorem primeLogError_bound (hM : 1 ≤ M)
    (ha : ∀ t : ℝ, 0 ≤ t → idealA K t ≤ M*t)
    (hx : 0 ≤ x) (hL : 1 ≤ L) (hp : p.Prime) {P : Ideal (𝓞 K)} (hP : P ∈ overPrime K p) :
    |primeLogError K x L p P| ≤
      (inertiaAt K p P : ℝ) * (log p / (p:ℝ)^2) * (3*M*x) := by
  obtain ⟨hf,he,_⟩ := overPrime_properties K hp hP
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hlog := log_natCast_nonneg p
  have hM0 := zero_lt_one.trans_le hM
  let f := inertiaAt K p P
  let q := (p:ℝ)^f
  have hpq : (p:ℝ) ≤ q := le_self_pow₀ (by linarith) (by unfold f; omega : f ≠ 0)
  have hq := hp2.trans hpq
  have ht := higher_prime_powers K hM ha hx hq L
  have ht' : (∑ k ∈ Ico 2 (L+1), idealA K (x / q^k)) ≤ 2 * (M*x/(p:ℝ)^2) :=
    ht.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hp0.le hpq _))
      (by norm_num))
  have hnn : 0 ≤ ∑ k ∈ Ico 2 (L+1), idealA K (x / q^k) :=
    sum_nonneg fun i _ => idealA_nonneg _ _
  rw [primeLogError, he, Nat.cast_pow, log_pow, ← mul_sum,
    ← Ico_add_one_right_eq_Icc, sum_eq_sum_Ico_succ_bot (by omega : 1 < L+1), pow_one]
  by_cases h : inertiaAt K p P = 1
  · rw [if_pos h, mul_add, show (inertiaAt K p P : ℝ) * log p *
        idealA K (x / (p:ℝ)^inertiaAt K p P) = log p * idealA K (x/p) by simp [h],
        add_sub_cancel_left, abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog) hnn)]
    refine (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ (inertiaAt K p P:ℝ) * log p)).trans ?_
    have ht'' : 2 * (M*x/(p:ℝ)^2) ≤ 3 * (M*x/(p:ℝ)^2) := by gcongr; norm_num
    exact (mul_le_mul_of_nonneg_left ht'' (by positivity : 0 ≤ (inertiaAt K p P:ℝ) * log p)).trans_eq
      (by ring)
  · have hpq' : (p : ℝ)^2 ≤ q := pow_le_pow_right₀ (by linarith) (by unfold f; omega)
    have hq0 : 0 < q := hp0.trans_le hpq
    have hfirst : idealA K (x / q) ≤ M*x/(p:ℝ)^2 := by
      refine (ha _ (by positivity)).trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpq'
    rw [if_neg h, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog)
      (add_nonneg (idealA_nonneg K _) hnn))]
    exact (mul_le_mul_of_nonneg_left (add_le_add hfirst ht')
      (by positivity : 0 ≤ (inertiaAt K p P:ℝ) * log p)).trans_eq (by ring)

theorem ideal_log_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      |logIdealSum K x - degreeLog K x| ≤ C*x := by
  obtain ⟨M,hM,ha⟩ := idealA_linear K
  obtain ⟨D,hD,hs⟩ := log_square_sum_bound
  have hM0 := zero_lt_one.trans_le hM
  refine ⟨(Module.finrank ℚ K : ℝ) * D * (3*M), by positivity, ?_⟩
  intro x hx
  have hx0 := zero_lt_one.trans_le hx
  let L := ⌈x⌉₊
  have hL : 1 ≤ L := Nat.ceil_pos.mpr hx0
  have he : logIdealSum K x - degreeLog K x =
      ∑ p ∈ primeThrough x, ∑ P ∈ overPrime K p, primeLogError K x L p P := by
    rw [logIdealSum, ideal_log_convolution K hx (Nat.le_ceil x), degreeLog, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [primeLogError, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
      degreeOne, inertiaAt, mul_assoc, L]
  rw [he]
  let N := (Module.finrank ℚ K : ℝ)
  have hb (p : ℕ) (hp : p ∈ primeThrough x) :
      |∑ P ∈ overPrime K p, primeLogError K x L p P| ≤ N * (log p / (p:ℝ)^2) * (3*M*x) := by
    have hpr := ((mem_primeThrough hx0.le).mp hp).1
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun P hP =>
      primeLogError_bound K hM ha hx0.le hL hpr hP)).trans ?_)
    rw [← sum_mul, ← sum_mul]
    have := log_natCast_nonneg p
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (total_inertia K hpr) (by positivity)) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hb).trans ?_)
  rw [← sum_mul, ← mul_sum]
  have ht := hs _ (fun p hp => ((mem_primeThrough hx0.le).mp hp).1.pos)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    (by positivity : 0 ≤ 3*M*x)).trans_eq (by ring)

theorem degreeLog_limit :
    Tendsto (fun x : ℝ => degreeLog K x / (x * log x)) atTop (𝓝 (dedekindZeta_residue K)) := by
  obtain ⟨C,hC,h⟩ := ideal_log_error K
  have ht : Tendsto (fun x => (logIdealSum K x - degreeLog K x) / (x * log x))
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_log_atTop)
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hx0 := zero_lt_one.trans hx
    rw [Function.comp_apply, abs_div, abs_of_pos (mul_pos hx0 (log_pos hx))]
    exact (div_le_div_of_nonneg_right (h x hx.le) (mul_pos hx0 (log_pos hx)).le).trans_eq
      (by rw [mul_comm C, mul_div_mul_left _ _ hx0.ne'])
  simpa only [sub_div, sub_sub_cancel, sub_zero] using (logIdeal_limit K).sub ht

theorem degreeOne_moment :
    Tendsto (fun x : ℝ => (∑ p ∈ primeThrough x, ((degreeOne K p : ℝ) / p) * log p) / log x)
      atTop (𝓝 1) :=
  degree_moment K (degreeLog_limit K) (fun _ hx => degreeOne_log_le K hx)

end PrimeFactors
