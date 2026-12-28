import PrimeFactors.ETBase

/-! The discrete Fejér kernel has exact mass HL, and at most a quarter
of this mass lies outside the arc of radius 16/H. -/

noncomputable section
namespace PrimeFactors.ET
open Real Finset
open scoped ComplexConjugate

theorem phase_lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    4*x ≤ ‖phase x - 1‖ := by
  have hs : 2*x ≤ sin (π*x) := by
    have he := Real.mul_le_sin (by positivity : 0 ≤ π*x)
      (by linarith [mul_le_mul_of_nonneg_left hu pi_pos.le])
    rwa [show 2/π * (π*x) = 2*x by field_simp] at he
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.norm_sub_one_sq_eq_of_norm_one (ph_norm _), phase,
    Complex.exp_ofReal_mul_I_re, mul_assoc, Real.cos_two_mul, Real.cos_sq']
  linarith only [pow_le_pow_left₀ (by positivity) hs 2]

private lemma phase_nat (x : ℝ) (n : ℕ) : phase (n * x) = phase x ^ n := by
  rw [phase, phase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma grid_cancel {n : ℤ} {L : ℕ} (hn : n ≠ 0) (hl : n.natAbs < L) :
    ∑ j ∈ range L, phase (n * grid L j) = 0 := by
  have hpos := (Int.natAbs_pos.mpr hn).trans hl
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hne : phase ((n : ℝ) / L) ≠ 1 := by
    intro he
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
    have hx : (n : ℝ) / L = (m : ℝ) := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_intCast]
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      rw [← hm]
      push_cast
      ring
    have hd : (L : ℤ) ∣ n := by
      refine ⟨m, ?_⟩
      have hh := (div_eq_iff hL).mp hx
      rw [mul_comm] at hh
      exact_mod_cast hh
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hn) hl (Int.natCast_dvd.mp hd)
  have hpow : phase ((n : ℝ) / L) ^ L = 1 := by
    rw [← phase_nat, mul_div_cancel₀ _ hL, ph_int]
  calc
    _ = ∑ j ∈ range L, phase ((n : ℝ) / L) ^ j := by
      refine sum_congr rfl fun j _ => ?_
      rw [← phase_nat, grid]
      congr 1
      ring
    _ = 0 := by rw [geom_sum_eq hne, hpow, sub_self, zero_div]

private lemma pair_sum {H L k l : ℕ} (hL : H < L) (hk : k ∈ range H) (hl : l ∈ range H) :
    ∑ j ∈ range L, phase (k * grid L j) * conj (phase (l * grid L j)) =
      if k = l then (L : ℂ) else 0 := by
  rw [mem_range] at hk hl
  split
  · next h => simp [h, Complex.mul_conj', ph_norm]
  · next h =>
      have hne : (k : ℤ) - l ≠ 0 := by omega
      have hlt : ((k : ℤ) - l).natAbs < L := by omega
      simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_add_neg (_ : ℝ), add_mul, neg_mul, ph_add, ph_neg]
        using grid_cancel hne hlt

/-- Orthogonality on the L-point grid leaves H diagonal pairs. -/
theorem mass {H L : ℕ} (hH : 1 ≤ H) (hL : 2*H ≤ L) :
    ∑ j ∈ Finset.range L, kernel H L j = (H:ℝ)*L := by
  have hex (j : ℕ) : (kernel H L j : ℂ) = ∑ k ∈ range H, ∑ l ∈ range H,
      phase (k * grid L j) * conj (phase (l * grid L j)) := by
    rw [kernel, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
  simp_rw [hex]
  rw [sum_comm]
  calc
    _ = ∑ _k ∈ range H, (L : ℂ) := by
      refine sum_congr rfl fun k hk => ?_
      rw [sum_comm, sum_congr rfl (fun l hl => pair_sum (by omega : H < L) hk hl), sum_ite_eq, if_pos hk]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

private lemma reflect_norm (x : ℝ) :
    ‖phase (1-x) - 1‖ = ‖phase x - 1‖ := by
  have h1 : phase 1 = 1 := by simpa using ph_int 1
  rw [sub_eq_add_neg (1 : ℝ), ph_add, h1, one_mul, ph_neg, ← map_one (starRingEnd ℂ),
    ← map_sub, Complex.norm_conj, map_one]

private lemma kernel_point {H L j : ℕ} {x : ℝ}
    (hx : 0 < x) (hu : x ≤ 1/2)
    (he : ‖phase x - 1‖ = ‖phase (grid L j) - 1‖) :
    kernel H L j ≤ (1 / x)^2 := by
  let u := phase (grid L j)
  have hl : 4*x ≤ ‖u - 1‖ := (phase_lower hx.le hu).trans_eq he
  have hgeom : ‖∑ k ∈ range H, u ^ k‖ * ‖u - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, show ‖u‖ = 1 from ph_norm _, one_pow, norm_one]
    norm_num
  rw [kernel]
  simp_rw [phase_nat]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [le_div_iff₀ hx]
  change ‖∑ k ∈ range H, u ^ k‖ * x ≤ 1
  linarith only [(mul_le_mul_of_nonneg_left hl (norm_nonneg (∑ k ∈ range H, u^k))).trans hgeom]

private lemma kernel_sides {H L j : ℕ} (hl : 0 < L) (hj : 0 < j) (hj' : j < L) :
    kernel H L j ≤ ((L : ℝ) / j)^2 + ((L : ℝ) / (L-j : ℕ))^2 := by
  have hl' : 0 < (L : ℝ) := Nat.cast_pos.mpr hl
  have hj0 : 0 < grid L j := div_pos (Nat.cast_pos.mpr hj) hl'
  have ht : 1 - grid L j = ((L-j : ℕ) : ℝ) / L := by
    rw [Nat.cast_sub hj'.le, grid, sub_div, div_self hl'.ne']
  rcases le_total (grid L j) (1/2) with h|h
  · apply le_add_of_le_of_nonneg _ (sq_nonneg _)
    have he := kernel_point (H := H) hj0 h rfl
    rwa [grid, one_div, inv_div] at he
  · apply le_add_of_nonneg_of_le (sq_nonneg _)
    have hx : 0 < 1 - grid L j := by
      rw [ht]
      exact div_pos (Nat.cast_pos.mpr (by omega)) hl'
    have he := kernel_point (H := H) hx (by linarith) (reflect_norm _)
    rwa [ht, one_div, inv_div] at he

/-- The inequality 1/j² ≤ 2(1/j - 1/(j+1)) sums without any
rounding loss at the lower endpoint. -/
private lemma inverse_tail {L T : ℕ} (hT : 0 < T) :
    (∑ j ∈ Ico T L, ((L : ℝ) / j)^2) ≤ 2 * (L : ℝ)^2 / T := by
  rcases le_total T L with h|h
  · let f (n : ℕ) := -(2 * (L : ℝ)^2 / n)
    calc
      _ ≤ ∑ j ∈ Ico T L, (f (j+1) - f j) := by
        refine sum_le_sum fun j hj => ?_
        have hj1 : 1 ≤ (j : ℝ) := by exact_mod_cast (hT.trans_le (mem_Ico.mp hj).1)
        have hj0 : 0 < (j : ℝ) := zero_lt_one.trans_le hj1
        unfold f
        rw [Nat.cast_add_one]
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_left hj1 (sq_nonneg (L : ℝ))]
      _ = f L - f T := sum_Ico_sub f h
      _ ≤ _ := by
        unfold f
        linarith only [show 0 ≤ 2 * (L : ℝ)^2 / L by positivity]
  · rw [Ico_eq_empty_of_le h, sum_empty]
    positivity

/-- At most one quarter of the kernel mass falls on the distant grid points. -/
theorem tail {H L : ℕ} (hH : 1 ≤ H) (hL : 2*H ≤ L) :
    ∑ j ∈ far H L, kernel H L j ≤ (H:ℝ)*L/4 := by
  have hl : 0 < L := by omega
  have hl' : 0 < (L : ℝ) := Nat.cast_pos.mpr hl
  have hh' : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  let T := ⌈16 * (L : ℝ) / H⌉₊
  have ht : 0 < T := Nat.ceil_pos.mpr (by positivity)
  have hm (j : ℕ) (hj : j ∈ far H L) : j ∈ Ico T L ∧ L-j ∈ Ico T L := by
    obtain ⟨hlj, hlow, hhigh⟩ := mem_filter.mp hj
    have hjl := mem_range.mp hlj
    have h1 : T ≤ j := by
      apply Nat.ceil_le.mpr
      rw [mul_div_right_comm]
      exact (le_div_iff₀ hl').mp hlow
    have h2 : T ≤ L-j := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_sub hjl.le, mul_div_right_comm]
      have h' := (div_le_iff₀ hl').mp hhigh
      linarith
    exact ⟨mem_Ico.mpr ⟨h1, hjl⟩, mem_Ico.mpr ⟨h2, by omega⟩⟩
  let F (j : ℕ) := ((L : ℝ) / j)^2
  have hs : ∑ j ∈ Ico T L, F j ≤ (H : ℝ)*L / 8 := by
    have htc : 16 * (L : ℝ) / H ≤ T := Nat.le_ceil _
    refine (inverse_tail ht).trans ((div_le_div_of_nonneg_left
      (by positivity) (by positivity) htc).trans_eq ?_)
    field_simp
    norm_num
  have hsub : far H L ⊆ Ico T L := fun j hj => (hm j hj).1
  have hinj : Set.InjOn (fun j => L-j) ↑(far H L) := by
    intro j hj k hk he
    have h1 := (mem_Ico.mp (hsub hj)).2
    have h2 := (mem_Ico.mp (hsub hk)).2
    dsimp at he
    omega
  have hsub' : (far H L).image (fun j => L-j) ⊆ Ico T L :=
    image_subset_iff.mpr (fun j hj => (hm j hj).2)
  calc
    _ ≤ ∑ j ∈ far H L, (F j + F (L-j)) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp (hsub hj)
      exact kernel_sides hl (ht.trans_le hlo) hhi
    _ ≤ (H : ℝ)*L / 8 + (H : ℝ)*L / 8 := by
      rw [sum_add_distrib, ← sum_image hinj]
      exact add_le_add ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans hs)
        ((sum_le_sum_of_subset_of_nonneg hsub' (fun _ _ _ => sq_nonneg _)).trans hs)
    _ = _ := by ring

end PrimeFactors.ET
