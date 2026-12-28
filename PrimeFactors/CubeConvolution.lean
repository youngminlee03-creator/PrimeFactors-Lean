import PrimeFactors.Mertens

/-! Average the factorization of principal ideals over a finite set of
algebraic integers. A uniform error for the distribution modulo ideals
will give a bounded remainder in the logarithmic prime sum. -/
noncomputable section
namespace PrimeFactors
open NumberField Ideal Real Finset Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def cubeMass (s : Finset (𝓞 K)) (Y : ℝ) (J : Ideal (𝓞 K)) : ℝ :=
  ((s.filter fun x => x ∈ J).card : ℝ) / Y

def cubeLog (s : Finset (𝓞 K)) (Y : ℝ) : ℝ :=
  (∑ x ∈ s, log (absNorm (Ideal.span {x}))) / Y

theorem cube_log_bound {s : Finset (𝓞 K)} {Y C : ℝ} (hY : 0 < Y) (hC : 1 ≤ C)
    (hc : (s.card : ℝ) = Y) (hs : ∀ x ∈ s, Y ≤ (absNorm (Ideal.span {x}) : ℝ) ∧
      (absNorm (Ideal.span {x}) : ℝ) ≤ C * Y) :
    |cubeLog s Y - log (C * Y)| ≤ log C := by
  have h₀ := zero_lt_one.trans_le hC
  have hl := log_nonneg hC
  have h₁ : log Y ≤ cubeLog s Y := by
    rw [cubeLog, le_div_iff₀ hY, mul_comm]
    calc
      _ = ∑ _ ∈ s, log Y := by rw [sum_const, nsmul_eq_mul, hc]
      _ ≤ _ := sum_le_sum fun x hx => log_le_log hY (hs x hx).1
  have h₂ : cubeLog s Y ≤ log (C * Y) := by
    rw [cubeLog, div_le_iff₀ hY, mul_comm]
    calc
      _ ≤ ∑ _ ∈ s, log (C * Y) :=
        sum_le_sum fun x hx => log_le_log (hY.trans_le (hs x hx).1) (hs x hx).2
      _ = _ := by rw [sum_const, nsmul_eq_mul, hc]
  rw [abs_of_nonpos (sub_nonpos.mpr h₂), log_mul h₀.ne' hY.ne']
  linarith

theorem cube_convolution {s : Finset (𝓞 K)} {Y X : ℝ} {L : ℕ} (hY : 0 < Y)
    (hs : ∀ x ∈ s, Y ≤ (absNorm (Ideal.span {x}) : ℝ) ∧ (absNorm (Ideal.span {x}) : ℝ) ≤ X)
    (hx : 0 ≤ X) (hL : X ≤ (L : ℝ)) :
    cubeLog s Y =
      ∑ p ∈ primeThrough X, ∑ P ∈ overPrime K p, ∑ k ∈ Icc 1 L,
        log (absNorm P) * cubeMass s Y (P ^ k) := by
  have hm (x : 𝓞 K) (h : x ∈ s) : Ideal.span {x} ∈ idealBox K X := by
    refine mem_idealBox.mpr ⟨?_,(hs x h).2⟩
    have ha := hY.trans_le (hs x h).1
    exact fun ht => (Nat.cast_pos.mp ha).ne' (Ideal.absNorm_eq_zero_iff.mpr ht)
  rw [cubeLog, sum_congr rfl (fun x hx' => log_ideal_powers hx hL (hm x hx')),
    sum_comm, sum_biUnion (over_disjoint K hx), sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun k _ => ?_
  simp only [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← sum_filter, sum_const,
    nsmul_eq_mul, cubeMass]
  ring

theorem cube_mass_bound {s : Finset (𝓞 K)} {T C D : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (ht : 0 < T) (hc : 1 ≤ C) (hd' : 1 ≤ D)
    (hs : ∀ x ∈ s, T^d ≤ (absNorm (Ideal.span {x}) : ℝ) ∧
      (absNorm (Ideal.span {x}) : ℝ) ≤ C * T^d)
    (he : ∀ J : Ideal (𝓞 K), J ≠ ⊥ → (absNorm J : ℝ) ≤ C * T^d →
      |cubeMass s (T^d) J - 1 / (absNorm J : ℝ)| ≤
        D / T * (absNorm J : ℝ) ^ ((1 : ℝ) / d - 1))
    (J : Ideal (𝓞 K)) (hj : J ≠ ⊥) :
    cubeMass s (T^d) J ≤ (1 + D * C) / (absNorm J : ℝ) := by
  have hp : (0 : ℝ) < absNorm J :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.mp hj))
  have hc' := zero_lt_one.trans_le hc
  have hD := zero_lt_one.trans_le hd'
  by_cases hJ : (absNorm J : ℝ) ≤ C * T^d
  · have hb : (absNorm J : ℝ) ^ ((1 : ℝ) / d) ≤ C * T := by
      rw [one_div]
      refine (rpow_le_rpow hp.le hJ (by positivity : 0 ≤ (d : ℝ)⁻¹)).trans ?_
      rw [Real.mul_rpow hc'.le (by positivity), pow_rpow_inv_natCast ht.le (by omega)]
      exact mul_le_mul_of_nonneg_right
        (rpow_le_self_of_one_le hc (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hd))) ht.le
    have ha := le_trans (le_abs_self _) (he J hj hJ)
    rw [Real.rpow_sub_one hp.ne'] at ha
    have hz := ha.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb hp.le)
      (by positivity))
    refine (sub_le_iff_le_add.mp hz).trans_eq ?_
    field_simp
    ring
  · have heq : s.filter (fun x => x ∈ J) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x h
      obtain ⟨hx,hx'⟩ := mem_filter.mp h
      have hdiv : J ∣ Ideal.span {x} :=
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hx')
      have ht' : (0:ℝ) < (absNorm (Ideal.span {x}) : ℝ) :=
        (pow_pos ht d).trans_le (hs x hx).1
      exact hJ ((Nat.cast_le.mpr (Nat.le_of_dvd (Nat.cast_pos.mp ht')
        (map_dvd absNorm hdiv))).trans (hs x hx).2)
    rw [cubeMass, heq, card_empty, Nat.cast_zero, zero_div]
    positivity

end PrimeFactors
