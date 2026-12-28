import PrimeFactors.ETBase

/-! Expand the discrete Fejér kernel, keeping the harmonic Fourier weights. -/
noncomputable section
namespace PrimeFactors.ET
open Real Finset
open scoped ComplexConjugate

private theorem tri_bound {H : ℕ} (u : ℕ → ℝ) (hu : ∀ h, 0 ≤ u h) :
    (∑ k ∈ range H, ∑ l ∈ range H, u (k-l)) ≤
      (H:ℝ) * ∑ h ∈ range H, u h + (H:ℝ)^2 * u 0 := by
  have hb (k : ℕ) (hk : k ∈ range H) :
      (∑ l ∈ range H, u (k-l)) ≤ (∑ h ∈ range H, u h) + H * u 0 := by
    let s := (range H).filter (fun l => l ≤ k)
    rw [← sum_filter_add_sum_filter_not (range H) (fun l => l ≤ k)]
    apply add_le_add
    · have hi : Set.InjOn (fun l => k-l) (↑s : Set ℕ) := by
        intro i hi j hj he
        have hi' := (mem_filter.mp hi).2
        have hj' := (mem_filter.mp hj).2
        dsimp at he
        omega
      change (∑ l ∈ s, u (k-l)) ≤ _
      rw [← sum_image hi]
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hu i)
      intro m hm
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hm
      exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_range.mp hk))
    · refine le_trans (b := ∑ _l ∈ (range H).filter (fun l => ¬ l ≤ k), u 0) ?_ ?_
      · exact le_of_eq (sum_congr rfl fun i hi => by
          rw [Nat.sub_eq_zero_of_le (le_of_not_ge (mem_filter.mp hi).2)])
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        ((card_filter_le _ _).trans_eq (card_range _))) (hu 0)
  refine (sum_le_sum hb).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

private def wave (v : ℕ → ℝ) (L k l : ℕ) :=
  ∑ j ∈ range L, (v j : ℂ) * (phase (k * grid L j) * conj (phase (l * grid L j)))

private theorem smooth_expansion (v : ℕ → ℝ) (H L : ℕ) :
    ((∑ j ∈ range L, kernel H L j * v j : ℝ) : ℂ) =
      ∑ k ∈ range H, ∑ l ∈ range H, wave v L k l := by
  rw [Complex.ofReal_sum]
  have he (j : ℕ) : (kernel H L j : ℂ) =
      ∑ k ∈ range H, ∑ l ∈ range H,
        phase (k * grid L j) * conj (phase (l * grid L j)) := by
    rw [kernel, Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul_sum]
  simp only [Complex.ofReal_mul,he, wave]
  simp_rw [mul_comm _ ((v _ : ℝ) : ℂ), mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm


theorem expansion_bound {v : ℕ → ℝ} {L H : ℕ} {N : ℝ} {u : ℕ → ℝ}
    (hu : ∀ h, 0 ≤ u h) (h0 : u 0 = 0)
    (hd : |∑ j ∈ range L, v j| ≤ N)
    (hf : ∀ h : ℕ, 1 ≤ h → h < H →
      ‖∑ j ∈ range L, (v j : ℂ) * phase ((h:ℝ) * grid L j)‖ ≤ u h) :
    |∑ j ∈ range L, kernel H L j * v j| ≤
      H * N + 2 * H * ∑ h ∈ range H, u h := by
  have hp (k l : ℕ) (hk : k < H) (h : l < k) : ‖wave v L k l‖ ≤ u (k-l) := by
    have he (j : ℕ) :
        phase (k * grid L j) * conj (phase (l * grid L j)) =
          phase (((k-l : ℕ):ℝ) * grid L j) := by
      rw [← ph_neg, ← ph_add, Nat.cast_sub h.le, sub_mul, sub_eq_add_neg]
    simpa only [wave, he] using hf (k-l) (by omega) (by omega)
  have hb (k : ℕ) (hk : k ∈ range H) (l : ℕ) (hl : l ∈ range H) :
      ‖wave v L k l‖ ≤ (if k=l then N else 0) + u (k-l) + u (l-k) := by
    rcases lt_trichotomy k l with h | h | h
    · have he : wave v L k l = conj (wave v L l k) := by
        simp only [wave, map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
        exact sum_congr rfl fun _ _ => by ring
      rw [he, Complex.norm_conj, if_neg h.ne, zero_add]
      exact le_add_of_nonneg_of_le (hu _) (hp _ _ (mem_range.mp hl) h)
    · subst l
      have he (x : ℝ) : phase x * conj (phase x) = 1 := by
        rw [Complex.mul_conj', ph_norm]
        norm_num
      simpa only [wave, he, mul_one, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
        if_true, Nat.sub_self, h0, add_zero] using hd
    · rw [if_neg h.ne',zero_add]
      exact le_add_of_le_of_nonneg (hp _ _ (mem_range.mp hk) h) (hu _)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, smooth_expansion]
  refine (norm_sum_le_of_le _ (fun i hi => norm_sum_le_of_le _ (hb i hi))).trans ?_
  simp only [sum_add_distrib, sum_ite_eq, mem_range]
  have hmain : (∑ i ∈ range H, if i < H then N else 0) = H*N := by
    rw [sum_congr rfl (g := fun _ => N) (fun i hi => if_pos (mem_range.mp hi)), sum_const,
      card_range, nsmul_eq_mul]
  rw [hmain, sum_comm (s := range H) (t := range H) (f := fun i j => u (j-i))]
  have ht := tri_bound (H := H) u hu
  rw [h0, mul_zero, add_zero] at ht
  linarith only [ht]


theorem harmonic_bound {H : ℕ} (hH : 1 ≤ H) :
    (∑ i ∈ range H, 1 / (i:ℝ)) ≤ 1 + log H := by
  have hi (i : ℕ) (_hi : i ∈ range H) :
      1 / (i:ℝ) ≤ (if i=1 then (1:ℝ) else 0) +
        (log ((i:ℝ)) - log (((i-1:ℕ):ℝ))) := by
    by_cases h0 : i = 0
    · subst i; simp
    by_cases h1 : i = 1
    · subst i; norm_num
    have hp : 0 < (i:ℝ) := by positivity
    have hq : 0 < ((i-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    rw [if_neg h1, zero_add, ← log_div hp.ne' hq.ne']
    refine le_trans (le_of_eq ?_) (one_sub_inv_le_log_of_pos (div_pos hp hq))
    rw [inv_div, Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one]
    field_simp
    ring
  refine (sum_le_sum hi).trans ?_
  have ht := sum_range_sub (fun i : ℕ => log (((i-1:ℕ):ℝ))) H
  simp only [Nat.add_sub_cancel,Nat.zero_sub,Nat.cast_zero,log_zero,sub_zero] at ht
  rw [sum_add_distrib,sum_ite_eq',ht]
  have hlog : log (((H-1:ℕ):ℝ)) ≤ log (H:ℝ) := by
    rcases eq_or_lt_of_le hH with e|e
    · rw [← e]; simp
    exact log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.sub_le _ _))
  split <;> linarith

end PrimeFactors.ET
