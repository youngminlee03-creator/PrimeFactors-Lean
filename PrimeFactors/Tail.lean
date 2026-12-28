import PrimeFactors.Kernel

/-! The cosine kernel concentrates around the nearest integer. We choose
t = X^(δ/2), k = floor(t^11), M = k+1, η = t^(-5). -/
noncomputable section
namespace PrimeFactors
open Real Finset Filter Topology

private theorem sin_lower {v η : ℝ} (hη : 0 < η) (hv : η ≤ v) (hv' : v ≤ 1-η) :
    2*η ≤ sin (π*v) := by
  have small (u : ℝ) (h : η ≤ u) (hl : u ≤ 1/2) : 2*η ≤ sin (π*u) := by
    have hpos := hη.trans_le h
    refine le_trans ?_ (mul_le_sin (x := π*u) (by positivity)
      (by nlinarith [Real.pi_pos]))
    have he : 2/π*(π*u) = 2*u := by field_simp
    rw [he]
    linarith
  by_cases h : v ≤ 1/2
  · exact small v hv h
  · rw [← sin_pi_sub, ← show π * (1 - v) = π - π*v by ring]
    exact small _ (by linarith) (by linarith)

theorem bump_decay {η x : ℝ} (k : ℕ) (hη : 0 < η)
    (hx : η ≤ |x|) (hx' : |x| ≤ 1-η) :
    bump k x ≤ exp (-4 * k * η^2) := by
  have h := sin_lower hη hx hx'
  have he : cos (π*|x|) = cos (π*x) := by
    rcases le_total 0 x with h0|h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, mul_neg, cos_neg]
  have hc : cos (π*x)^2 ≤ exp (-4 * η^2) := by
    rw [← he]
    refine le_trans ?_ (add_one_le_exp _)
    nlinarith [sin_sq_add_cos_sq (π * |x|)]
  unfold bump
  refine (pow_le_pow_left₀ (sq_nonneg _) hc k).trans_eq ?_
  rw [← exp_nat_mul]
  congr 1
  ring

def freq (t : ℝ) : ℕ := ⌊t^11⌋₊

theorem freq_bounds {t : ℝ} (ht : 2 ≤ t) :
    t^11 / 2 ≤ (freq t : ℝ) ∧ (freq t : ℝ) ≤ t^11 ∧
    t^5 ≤ ((freq t + 1 : ℕ) : ℝ) ∧ ((freq t + 1 : ℕ) : ℝ) ≤ 2*t^11 := by
  have ht1 : 1 ≤ t := by linarith
  have hlt : t^11 < (freq t : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : t^5 ≤ t^11 := pow_le_pow_right₀ ht1 (by decide)
  have h2 : 2 ≤ t^5 := ht.trans (le_self_pow₀ ht1 (by decide))
  have h3 : (freq t : ℝ) ≤ t^11 := Nat.floor_le (by positivity)
  rw [Nat.cast_succ]
  exact ⟨by linarith,h3,by linarith,by linarith⟩

theorem freq_tail {t : ℝ} (ht : 2 ≤ t)
    (x : ℝ) (hx : 1/t^5 ≤ |x|) (hx' : |x| ≤ 1-1/t^5) :
    bump (freq t) x ≤ exp (-t) := by
  have ht0 : 0 < t := by linarith
  refine (bump_decay _ (by positivity) hx hx').trans (exp_le_exp.mpr ?_)
  have h := (freq_bounds ht).1
  field_simp
  nlinarith

theorem freq_coeff {t : ℝ} (ht : 2 ≤ t) (htail : t^16 * exp (-t) ≤ 1/2) :
    let M : ℝ := ((freq t + 1 : ℕ) : ℝ)
    4*(1/t^5) + 4/M + M*exp (-t) ≤ 9/t^5 := by
  have ht0 : 0 < t := by linarith
  obtain ⟨_,_,hm,hm'⟩ := freq_bounds ht
  have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (by positivity) hm
  have h₂ : 2*t^11 * exp (-t) ≤ 1/t^5 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [htail]
  have h₃ := (mul_le_mul_of_nonneg_right hm' (exp_pos _).le).trans h₂
  dsimp
  rw [show 9/t^5 = 4*(1/t^5) + 4/t^5 + 1/t^5 by ring]
  exact add_le_add (add_le_add le_rfl h₁) h₃

theorem eventual_grid_parameters (d : ℕ) :
    ∀ᶠ X : ℝ in atTop, let t := X ^ (delta d / 2)
                       2 ≤ t ∧ log X ≤ t ∧ t^16 * exp (-t) ≤ 1/2 := by
  have hδ := half_pos (delta_pos d)
  have ht := tendsto_rpow_atTop hδ
  have h₁ := (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero
  have h₂ := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 16).comp ht
  filter_upwards [ht.eventually (eventually_ge_atTop 2), h₁.eventually_lt_const zero_lt_one,
    h₂.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with X hx h h'
  exact ⟨hx, ((div_lt_one (by linarith : 0 < X ^ (delta d / 2))).mp h).le, h'.le⟩

end PrimeFactors
