import PrimeFactors.Kernel

/-!
# Finite Fourier smoothing

Multiplication by cos²(πx) replaces each Fourier coefficient by the
weighted average of the coefficients at the current and two adjacent
frequencies, with weights 1/2, 1/4, 1/4. Thus a uniform Fourier error
bound is preserved for the frequencies within the smaller cutoff.
The grid has vanishing nonzero Fourier sums below its size.
-/

noncomputable section
namespace PrimeFactors
open Real Finset
open scoped ComplexConjugate

private lemma unit_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma phase_additive (x y : ℝ) : phase (x + y) = phase x * phase y := by
  rw [phase, phase, phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma phase_opp (x : ℝ) : phase (-x) = conj (phase x) := by
  rw [phase, phase, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    mul_neg, Complex.ofReal_neg, neg_mul, mul_neg]

private lemma phase_nsmul (x : ℝ) (m : ℕ) : phase (m * x) = phase x ^ m := by
  rw [phase, phase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma phase_integer (h : ℤ) : phase (h : ℝ) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I h using 2
  push_cast
  ring

private lemma phase_one_implies_integer {x : ℝ} (h : phase x = 1) :
    ∃ n : ℤ, x = (n : ℝ) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨n, Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_intCast]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  rw [← hn]
  push_cast
  ring

private lemma cos_square_phase (x : ℝ) :
    ((Real.cos (π * x) ^ 2 : ℝ) : ℂ) = (2 + phase x + phase (-x)) / 4 := by
  rw [Real.cos_sq, ← mul_assoc]
  simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_cos, Complex.cos, phase, mul_neg, Complex.ofReal_neg]
  ring

variable {ι κ : Type*}

/-- Fourier sum with a power of the smoothing kernel as a weight. -/
private def trigMoment (s : Finset ι) (z : ι → ℝ) (k : ℕ) (h : ℤ) : ℂ :=
  ∑ i ∈ s, phase ((h : ℝ) * z i) * (bump k (z i) : ℂ)

private lemma trigMoment_center (s : Finset ι) (z : ι → ℝ) (k : ℕ) :
    trigMoment s z k 0 = ((∑ i ∈ s, bump k (z i) : ℝ) : ℂ) := by
  simp [trigMoment, phase, Complex.ofReal_sum]

private lemma trigMoment_const (s : Finset ι) (z : ι → ℝ) :
    trigMoment s z 0 0 = (s.card : ℂ) := by
  simp [trigMoment_center, bump]

private lemma trigMoment_neg (s : Finset ι) (z : ι → ℝ) (h : ℤ) :
    trigMoment s z 0 (-h) = conj (trigMoment s z 0 h) := by
  simp only [trigMoment, bump, pow_zero, Complex.ofReal_one, mul_one, map_sum,
    Int.cast_neg, neg_mul, phase_opp]

private lemma trigMoment_shift (s : Finset ι) (z : ι → ℝ) (h : ℤ) (y : ℝ) :
    trigMoment s (fun i => z i - y) 0 h =
      phase (-((h : ℝ) * y)) * trigMoment s z 0 h := by
  simp only [trigMoment, bump, pow_zero, Complex.ofReal_one, mul_one, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← phase_additive]
  congr 1
  ring

/-- The three-term finite Fourier expansion used at each induction step. -/
private lemma trigMoment_step (s : Finset ι) (z : ι → ℝ) (k : ℕ) (h : ℤ) :
    trigMoment s z (k + 1) h =
      (2 * trigMoment s z k h + trigMoment s z k (h + 1) + trigMoment s z k (h - 1)) / 4 := by
  rw [trigMoment, trigMoment, trigMoment, trigMoment, div_eq_mul_inv, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have hplus : ((h + 1 : ℤ) : ℝ) * z i = (h : ℝ) * z i + z i := by
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul]
  have hminus : ((h - 1 : ℤ) : ℝ) * z i = (h : ℝ) * z i + -(z i) := by
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_eq_add_neg]
  have hb : bump (k + 1) (z i) = bump k (z i) * Real.cos (π * z i) ^ 2 :=
    pow_succ _ _
  rw [hplus, hminus, phase_additive, phase_additive, hb, Complex.ofReal_mul, cos_square_phase]
  ring

private lemma average_bound {a b c : ℂ} {E : ℝ} (ha : ‖a‖ ≤ E)
    (hb : ‖b‖ ≤ E) (hc : ‖c‖ ≤ E) : ‖(2 * a + b + c) / 4‖ ≤ E := by
  rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  have hab := norm_add_le (2 * a) b
  rw [norm_mul, Complex.norm_ofNat] at hab
  linarith only [ha, hb, hc, hab, norm_add_le (2 * a + b) c]

/-- Errors bounded by E for |h| ≤ K remain bounded by E after k
smoothing steps at frequencies |h| ≤ K-k. -/
private lemma transfer_trigMoments {s : Finset ι} {t : Finset κ} {z : ι → ℝ} {w : κ → ℝ}
    {K : ℕ} {E : ℝ} {c : ℂ}
    (hf : ∀ h : ℤ, h.natAbs ≤ K → ‖trigMoment s z 0 h - c * trigMoment t w 0 h‖ ≤ E)
    (k : ℕ) (h : ℤ) (hk : h.natAbs + k ≤ K) :
    ‖trigMoment s z k h - c * trigMoment t w k h‖ ≤ E := by
  induction k generalizing h with
  | zero => exact hf h hk
  | succ k ih =>
    rw [trigMoment_step, trigMoment_step]
    have havg := average_bound (ih h (by omega))
      (ih (h + 1) (by omega)) (ih (h - 1) (by omega))
    refine le_of_eq_of_le (congrArg (fun u : ℂ => ‖u‖) ?_) havg
    ring

/-- Geometric cancellation of each nonconstant mode below the grid size.
The shift x may be any real number. -/
private lemma grid_trigMoment_zero {M : ℕ} {h : ℤ} (hh : h ≠ 0) (hM : h.natAbs < M)
    (x : ℝ) : trigMoment (range M) (fun j => x - grid M j) 0 h = 0 := by
  have hpos := (Int.natAbs_pos.mpr hh).trans hM
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hne : phase (-(h : ℝ) / M) ≠ 1 := by
    intro he
    obtain ⟨n, hn⟩ := phase_one_implies_integer he
    have hdiv : (M : ℤ) ∣ -h := by
      refine ⟨n, ?_⟩
      have hn' := (div_eq_iff hm).mp hn
      rw [mul_comm] at hn'
      exact_mod_cast hn'
    have hd := Int.natCast_dvd.mp hdiv
    rw [Int.natAbs_neg] at hd
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hh) hM hd
  have hp : phase (-(h : ℝ) / M) ^ M = 1 := by
    rw [← phase_nsmul, mul_div_cancel₀ _ hm, ← Int.cast_neg]
    exact phase_integer _
  calc
    _ = phase ((h : ℝ) * x) * ∑ j ∈ range M, phase (-(h : ℝ) / M) ^ j := by
      simp only [trigMoment, bump, pow_zero, Complex.ofReal_one, mul_one, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← phase_nsmul, ← phase_additive]
      congr 1
      unfold grid
      ring
    _ = 0 := by rw [geom_sum_eq hne, hp, sub_self, zero_div, mul_zero]

private lemma smooth_grid {s : Finset ι} {z : ι → ℝ} {k M : ℕ} {E : ℝ}
    (hk : k < M) (he : 0 ≤ E)
    (hf : ∀ h : ℤ, h ≠ 0 → h.natAbs ≤ k → ‖trigMoment s z 0 h‖ ≤ E) :
    |(∑ i ∈ s, bump k (z i)) - (s.card : ℝ) * gridMass M k / M| ≤ E := by
  have hm : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_le k |>.trans_lt hk))
  have hb (h : ℤ) (hh : h.natAbs ≤ k) :
      ‖trigMoment s z 0 h - (s.card : ℂ) / M *
        trigMoment (range M) (fun j => 0 - grid M j) 0 h‖ ≤ E := by
    by_cases hz : h = 0
    · subst h
      rw [trigMoment_const, trigMoment_const, card_range, div_mul_cancel₀ _ hm, sub_self, norm_zero]
      exact he
    · rw [grid_trigMoment_zero hz (hh.trans_lt hk) 0, mul_zero, sub_zero]
      exact hf h hz hh
  have h0 := transfer_trigMoments hb k 0 (by simp)
  rw [trigMoment_center, trigMoment_center] at h0
  have heq : (((∑ i ∈ s, bump k (z i)) - (s.card : ℝ) * gridMass M k / M : ℝ) : ℂ) =
      ((∑ i ∈ s, bump k (z i) : ℝ) : ℂ) -
      (s.card : ℂ) / M * (gridMass M k : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_natCast]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, heq]
  exact h0

/-- Every translate of the M-point grid gives the same sum for k < M. -/
theorem grid_mass_eq {k M : ℕ} (hk : k < M) (x : ℝ) :
    ∑ j ∈ range M, bump k (x - grid M j) = gridMass M k := by
  have h := smooth_grid (s := range M) (z := fun j => x - grid M j) hk (le_refl 0)
    (fun h hn ht => by rw [grid_trigMoment_zero hn (ht.trans_lt hk), norm_zero])
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_le k |>.trans_lt hk))
  rw [card_range, mul_comm (M : ℝ), mul_div_cancel_right₀ _ hm, abs_nonpos_iff, sub_eq_zero] at h
  exact h

/-- Extending to negative frequencies costs nothing, since the associated
sums are conjugate. Real shifts multiply each Fourier sum by a unit phase. -/
theorem grid_fourier {ι : Type*} {s : Finset ι} {z : ι → ℝ} {k M : ℕ} {E : ℝ}
    (hk : k < M) (he : 0 ≤ E) (hf : FourierBound s z k E) (y : ℝ) :
    |(∑ i ∈ s, bump k (z i - y)) - (s.card : ℝ) * gridMass M k / M| ≤ E := by
  apply smooth_grid (s := s) (z := fun i => z i - y) hk he
  intro h hn ht
  rw [trigMoment_shift, norm_mul, unit_phase, one_mul]
  have hp : ‖trigMoment s z 0 h.natAbs‖ ≤ E := by
    simpa only [trigMoment, bump, pow_zero, Complex.ofReal_one, mul_one, Int.cast_natCast]
      using hf h.natAbs (Int.natAbs_pos.mpr hn) ht
  rcases le_or_gt 0 h with hpos | hneg
  · rwa [← Int.eq_natAbs_of_nonneg hpos] at hp
  · have heq : h = -(h.natAbs : ℤ) := by omega
    rw [heq, trigMoment_neg, Complex.norm_conj]
    exact hp

end PrimeFactors
