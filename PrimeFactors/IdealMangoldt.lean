import PrimeFactors.IdealMangoldtSeries
import PrimeFactors.KummerRoots
import PrimeFactors.PowerToFQ

/-!
# From the ideal prime number theorem to the polynomial root estimate

For every rational prime above the square root of the cutoff the only
possible contributors to the ideal Chebyshev sum are degree-one primes
with exponent one. A single prime ideal contributes at most log x in total.
-/

noncomputable section
namespace PrimeFactors
open NumberField Ideal Real Finset Filter
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

private def powerContribution (x : ℝ) (P : Ideal (𝓞 K)) : ℝ :=
  ∑ k ∈ Icc 1 ⌊x⌋₊, if absNorm P ^ k ∈ Icc 1 ⌊x⌋₊ then log (absNorm P) else 0

private theorem sum_powerContribution (x : ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, idealMangoldt K n =
      ∑ p ∈ primeThrough x, ∑ P ∈ overPrime K p, powerContribution K x P := by
  simpa only [mul_one, primeThrough, Nat.floor_natCast, powerContribution]
    using idealMangoldt_weighted K (s := Icc 1 ⌊x⌋₊) (n := ⌊x⌋₊) (Subset.refl _) (fun _ => 1)

private theorem powerContribution_le {x : ℝ} (hx : 1 ≤ x) (P : Ideal (𝓞 K)) :
    0 ≤ powerContribution K x P ∧ powerContribution K x P ≤ log x := by
  unfold powerContribution
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _), ?_⟩
  let S := (Icc 1 ⌊x⌋₊).filter fun k => absNorm P ^ k ∈ Icc 1 ⌊x⌋₊
  change (S.card : ℝ) * log (absNorm P) ≤ log x
  rcases S.eq_empty_or_nonempty with h | h
  · simpa [h] using log_nonneg hx
  let m := S.max' h
  have hnorm := mem_Icc.mp (mem_filter.mp (S.max'_mem h)).2
  have hsub : S ⊆ Icc 1 m := fun k hk =>
    mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hk).1).1,S.le_max' k hk⟩
  have hcard : S.card ≤ m := by simpa using card_le_card hsub
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (log_natCast_nonneg _)).trans ?_
  rw [← log_pow, ← Nat.cast_pow]
  exact log_le_log (Nat.cast_pos.mpr hnorm.1)
    ((Nat.le_floor_iff (zero_le_one.trans hx)).mp hnorm.2)

private theorem powerContribution_large {x : ℝ} (hx : 1 ≤ x) {p : ℕ} (hp : p.Prime)
    (hpx : (p:ℝ) ≤ x) (hbig : √x < p) {P : Ideal (𝓞 K)} (hP : P ∈ overPrime K p) :
    powerContribution K x P = if inertiaAt K p P = 1 then log p else 0 := by
  obtain ⟨hf,heq,_⟩ := overPrime_properties K hp hP
  have h₂ : ⌊x⌋₊ < p^2 := by
    have hlt := (sqrt_lt (zero_le_one.trans hx) (Nat.cast_nonneg p)).mp hbig
    exact Nat.lt_of_not_ge fun he => hlt.not_ge (by
      simpa using (Nat.le_floor_iff (zero_le_one.trans hx)).mp he)
  have hmem : (1:ℕ) ∈ Icc 1 ⌊x⌋₊ := mem_Icc.mpr ⟨le_rfl, Nat.floor_pos.mpr hx⟩
  unfold powerContribution
  rw [sum_eq_single_of_mem 1 hmem, pow_one,heq]
  · split
    next hm =>
      have hm' := (mem_Icc.mp hm).2
      have h₁ : inertiaAt K p P = 1 := by
        by_contra h
        exact h₂.not_ge ((Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ inertiaAt K p P)).trans hm')
      rw [h₁,pow_one, if_pos rfl]
    next hm =>
      rw [if_neg]
      intro h₁
      exact hm (by rw [h₁,pow_one]; exact mem_Icc.mpr ⟨hp.pos,Nat.le_floor hpx⟩)
  · intro k hk hne
    have hk₁ := (mem_Icc.mp hk).1
    refine if_neg fun hm => h₂.not_ge ?_
    apply le_trans _ (mem_Icc.mp hm).2
    exact (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ k)).trans
      (Nat.pow_le_pow_left (norm_ge_prime K hp hP) k)

private theorem sum_powerContribution_bound {x : ℝ} (hx : 1 ≤ x)
    {p : ℕ} (hp : p.Prime) (hpx : (p:ℝ) ≤ x) :
    |(∑ P ∈ overPrime K p, powerContribution K x P) - (degreeOne K p : ℝ) * log p| ≤
      if (p:ℝ) ≤ √x then (Module.finrank ℚ K : ℝ) * log x else 0 := by
  have heq : (degreeOne K p : ℝ) * log p =
      ∑ P ∈ overPrime K p, if inertiaAt K p P = 1 then log p else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [heq]
  split
  next h =>
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (total_inertia K hp) (log_nonneg hx))
    rw [sum_mul]
    refine sum_le_sum fun P hP => ?_
    have hi : (1:ℝ) ≤ inertiaAt K p P := Nat.one_le_cast.mpr (overPrime_properties K hp hP).1
    refine le_trans ?_ (le_mul_of_one_le_left (log_nonneg hx) hi)
    obtain ⟨hl,hu⟩ := powerContribution_le K hx P
    split
    · rw [abs_sub_le_iff]
      constructor <;> linarith only [hl,hu,log_natCast_nonneg p,log_le_log (Nat.cast_pos.mpr hp.pos) hpx]
    · rwa [sub_zero, abs_of_nonneg hl]
  next h =>
    rw [sum_congr rfl (fun _ hP => powerContribution_large K hx hp hpx (lt_of_not_ge h) hP),
      sub_self, abs_zero]

/-- The contribution of higher powers and prime ideals of degree greater
than one is at most [K:ℚ] √x log x. -/
theorem idealMangoldt_degreeOne {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Icc 1 ⌊x⌋₊, idealMangoldt K n) -
      (∑ p ∈ primeThrough x, (degreeOne K p : ℝ) * log p)| ≤
        (Module.finrank ℚ K : ℝ) * (√x * log x) := by
  rw [sum_powerContribution, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum fun p hp =>
    let h := (mem_primeThrough (zero_le_one.trans hx)).mp hp
    sum_powerContribution_bound K hx h.1 h.2).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_left_comm (Module.finrank ℚ K : ℝ)]
  have hsub : ((primeThrough x).filter fun p : ℕ => (p:ℝ) ≤ √x) ⊆ Icc 1 ⌊√x⌋₊ := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨((mem_primeThrough (zero_le_one.trans hx)).mp hp).1.pos,Nat.le_floor hp'⟩
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (log_nonneg hx))
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  simpa using (Nat.floor_le (sqrt_nonneg x))

private theorem sqrt_log_decay {a x : ℝ} (hx : 1 ≤ x) (hl : (4*a)^2 ≤ log x) :
    1 ≤ x * exp (-a * √(log x)) ∧
      √x * log x ≤ 4 * (x * exp (-a * √(log x))) := by
  have hx₀ := zero_lt_one.trans_le hx
  have h₁ := mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le hl) (sqrt_nonneg (log x))
  rw [← sq, sq_sqrt (log_nonneg hx)] at h₁
  have h₂ : x ^ ((1:ℝ)/2 + 1/4) ≤ x * exp (-a * √(log x)) := by
    rw [rpow_def_of_pos hx₀]
    conv_rhs => lhs; rw [← exp_log hx₀]
    rw [← exp_add, exp_le_exp]
    linarith only [h₁]
  refine ⟨(one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/2 + 1/4)).trans h₂, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 4))
  rw [rpow_add hx₀, ← sqrt_eq_rpow]
  have h₃ := log_le_rpow_div hx₀.le (by norm_num : (0:ℝ) < 1/4)
  linarith only [mul_le_mul_of_nonneg_left h₃ (sqrt_nonneg x)]

/-- Dedekind's prime ideal theorem with exponential error implies (FQ).
Only the field generated by a root of the polynomial is used. -/
theorem idealMangoldt_to_fq {F : Polynomial ℤ}
    (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    (h : ∀ (K : Type) [Field K] [NumberField K], ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ᶠ x : ℝ in atTop, |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, idealMangoldt K n) - x| ≤
        C * x * exp (-a * sqrt (log x))) :
    FordQian F := by
  obtain ⟨L,_,_,hL⟩ := exists_degreeOne hirr
  obtain ⟨N,hN⟩ := eventually_atTop.mp hL
  obtain ⟨a,C,ha,hC,hpsi⟩ := h L
  let g := fun p : ℕ => (rho F p : ℝ) * log p - (degreeOne L p : ℝ) * log p
  let E := ∑ p ∈ primeThrough N, g p
  refine fordQian_of_theta_exp ⟨a, |E| + 4 * (Module.finrank ℚ L : ℝ) + C, ha, by positivity, ?_⟩
  filter_upwards [hpsi,eventually_ge_atTop (N : ℝ),eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop ((4*a)^2)] with x hxpsi hxN hx hlog
  have hx₀ := zero_le_one.trans hx
  have hsub : primeThrough N ⊆ primeThrough x := fun p hp => by
    obtain ⟨hpr,hp'⟩ := (mem_primeThrough (Nat.cast_nonneg N)).mp hp
    exact (mem_primeThrough hx₀).mpr ⟨hpr,hp'.trans hxN⟩
  have heq : E = ∑ p ∈ primeThrough x, g p := by
    apply sum_subset hsub
    intro p hp hn
    have hpr := ((mem_primeThrough hx₀).mp hp).1
    have hnp : N ≤ p := le_of_not_gt fun hlt => hn ((mem_primeThrough
      (Nat.cast_nonneg N)).mpr ⟨hpr, Nat.cast_le.mpr hlt.le⟩)
    simp [g,hN _ hnp hpr]
  have h₁ := idealMangoldt_degreeOne L hx
  rw [abs_sub_comm] at h₁
  obtain ⟨h₂,h₃⟩ := sqrt_log_decay hx hlog
  refine (abs_sub_le _ (∑ p ∈ primeThrough x, (degreeOne L p : ℝ) * log p) _).trans ?_
  refine (add_le_add le_rfl ((abs_sub_le _ (∑ n ∈ Icc 1 ⌊x⌋₊, idealMangoldt L n) _).trans
    (add_le_add h₁ hxpsi))).trans ?_
  simp only [g,sum_sub_distrib] at heq
  rw [← heq]
  linarith only [le_mul_of_one_le_right (abs_nonneg E) h₂,
    mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ L))]

end PrimeFactors
