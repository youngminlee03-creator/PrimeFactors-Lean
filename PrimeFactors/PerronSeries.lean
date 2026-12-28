import PrimeFactors.PerronMain

noncomputable section
open Set MeasureTheory Complex
namespace PrimeFactors.Perron

def smoothed (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (x - n)

def coeff (f : ℕ → ℝ) (n : ℕ) : ℂ := f n

theorem mul_int {g : ℂ → ℂ} {x σ : ℝ} (hx : 0 < x)
    (hg : VerticalIntegrable g σ) :
    Integrable (fun t => ((x⁻¹ : ℝ) : ℂ) ^ (-line σ t) * g (line σ t)) := by
  have hc : Continuous (fun t => ((x⁻¹ : ℝ) : ℂ) ^ (-line σ t)) :=
    continuous_const.cpow (by unfold line; fun_prop) fun _ => Or.inl (by simpa using hx)
  exact hg.bdd_mul hc.aestronglyMeasurable ⟨(x⁻¹) ^ (-σ),fun t => by
    rw [norm_cpow_eq_rpow_re_of_pos (inv_pos.mpr hx),neg_re,line_re]⟩

private theorem term_val {x : ℝ} (hx : 0 < x) (z : ℂ) (f : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    V x z * LSeries.term (coeff f) z n = coeff f n * V (x/n) z := by
  rw [LSeries.term_of_ne_zero hn,V,V,inv_div,div_eq_mul_inv (n : ℝ) x,ofReal_mul,
    mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (inv_pos.mpr hx).le,ofReal_natCast,cpow_neg (n : ℂ)]
  ring

theorem series_formula {σ x : ℝ} (hσ : 1 < σ) (hx : 1 ≤ x) (f : ℕ → ℝ)
    (hf : LSeriesSummable (coeff f) σ) :
    (1 / (2 * Real.pi) : ℝ) •
      (∫ t : ℝ, V x (line σ t) * LSeries (coeff f) (line σ t)) =
        ((smoothed f x / x : ℝ) : ℂ) := by
  let D := fun (n : ℕ) (t : ℝ) => V x (line σ t) * LSeries.term (coeff f) (line σ t) n
  have hx0 := zero_lt_one.trans_le hx
  have hs : 1/2 ≤ σ := by linarith
  have hd (n : ℕ) : Integrable (D n) := by
    by_cases hn : n = 0
    · simp [D,hn]
    have hy : 0 < x / n := by positivity
    simp only [D,term_val hx0 _ _ hn]
    exact (mul_int hy (kernel_int hs)).const_mul _
  have hn (n : ℕ) (t : ℝ) : ‖D n t‖ =
      ‖LSeries.term (coeff f) σ n‖ * (x^σ * ‖kernel (line σ t)‖) := by
    unfold D
    rw [norm_mul,V_norm hx0,line_re,mul_comm]
    simp only [LSeries.norm_term_eq,line_re,ofReal_re]
  have hsum : Summable fun n => ∫ t : ℝ, ‖D n t‖ := by
    simp_rw [hn, integral_const_mul]
    exact (Summable.norm hf).mul_right _
  have ht (t : ℝ) : V x (line σ t) * LSeries (coeff f) (line σ t) = ∑' n, D n t := by
    simp only [D,tsum_mul_left,LSeries]
  simp_rw [ht]
  rw [← integral_tsum_of_summable_integral_norm hd hsum,Complex.real_smul,← tsum_mul_left]
  have hi (n : ℕ) (hn' : n ≠ 0) :
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, D n t) =
        (f n : ℂ) * (max (1 - n / x) 0 : ℝ) := by
    have hy : 0 < x / n := by positivity
    have hi := invert_ramp hs hy
    rw [Complex.real_smul, ramp_eq (inv_pos.mpr hy), inv_div] at hi
    simp only [D, term_val hx0 _ _ hn',integral_const_mul]
    rw [mul_left_comm,hi]
    rfl
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  · rw [smoothed,Finset.sum_div,ofReal_sum]
    refine Finset.sum_congr rfl fun n hn' => ?_
    obtain ⟨hn₀,hn₁⟩ := Finset.mem_Icc.mp hn'
    have hle := (Nat.le_floor_iff hx0.le).mp hn₁
    rw [hi n (by omega), max_eq_left (sub_nonneg.mpr ((div_le_one hx0).mpr hle)),← ofReal_mul]
    congr 1
    field_simp
  · intro n hn'
    by_cases hz : n = 0
    · simp [D,hz]
    have hlt : x < (n : ℝ) :=
      lt_of_not_ge fun hn₀ => hn' (Finset.mem_Icc.mpr ⟨by omega,Nat.le_floor hn₀⟩)
    rw [hi n hz,max_eq_right (sub_nonpos.mpr ((one_le_div hx0).mpr hlt.le))]
    simp

end PrimeFactors.Perron
