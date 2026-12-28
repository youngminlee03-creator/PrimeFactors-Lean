import PrimeFactors.IdealCount

/-! Recovering the first logarithmic moment of degree-one primes from
the corresponding ideal-count convolution. -/

noncomputable section
namespace PrimeFactors
open NumberField Finset Real Filter Topology

variable (K : Type) [Field K] [NumberField K]

def degreeLog (x : ℝ) := ∑ p ∈ primeThrough x,
  (degreeOne K p : ℝ) * Real.log p * idealA K (x / p)

/-- Uniform linear approximation, with a bounded error for small arguments. -/
theorem idealA_approx {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 ≤ t →
      |idealA K t - dedekindZeta_residue K * t| ≤ η * t + D := by
  have hc := dedekindZeta_residue_pos K
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (((Metric.tendsto_nhds.mp (idealA_limit K)) η hη).and (eventually_gt_atTop (0 : ℝ)))
  have ht : 0 < T := (hT T le_rfl).2
  have hA := idealA_nonneg K T
  refine ⟨idealA K T + dedekindZeta_residue K * T, by positivity, ?_⟩
  intro t ht0
  rcases le_total t T with h | h
  · apply abs_le.mpr
    have h₁ := idealA_mono K h
    have h₂ := mul_le_mul_of_nonneg_left h hc.le
    have h₃ := mul_nonneg hη.le ht0
    constructor <;> linarith [idealA_nonneg K t, mul_nonneg hc.le ht0]
  · obtain ⟨hε, ht'⟩ := hT t h
    have hratio : idealA K t / t - dedekindZeta_residue K =
        (idealA K t - dedekindZeta_residue K * t) / t := by
      rw [sub_div, mul_div_cancel_right₀ _ ht'.ne']
    rw [Real.dist_eq, hratio, abs_div, abs_of_pos ht', div_lt_iff₀ ht'] at hε
    exact le_add_of_le_of_nonneg hε.le (by positivity)

private def degreeSum (x : ℝ) : ℝ :=
  ∑ p ∈ primeThrough x, ((degreeOne K p : ℝ) / p) * Real.log p

/-- The relative error is proportional to the moment itself. The bounded
error contributes at most a constant divided by log x after normalization. -/
private theorem degreeLog_approx {η D C x : ℝ} (hx : 1 < x) (hD : 0 ≤ D)
    (ha : ∀ t : ℝ, 0 ≤ t → |idealA K t - dedekindZeta_residue K * t| ≤ η * t + D)
    (hc : (∑ p ∈ primeThrough x, (degreeOne K p : ℝ) * Real.log p) ≤ C * x) :
    |degreeLog K x / (x * Real.log x) - dedekindZeta_residue K * (degreeSum K x / Real.log x)| ≤
      η * (degreeSum K x / Real.log x) + D * C / Real.log x := by
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  let c := dedekindZeta_residue K
  have hraw : |degreeLog K x - c * x * degreeSum K x| ≤ η * x * degreeSum K x + D * (C * x) := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hD))
    unfold degreeLog degreeSum
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    have hw := mul_nonneg (Nat.cast_nonneg (α := ℝ) (degreeOne K p)) (log_natCast_nonneg p)
    calc
      _ = |((degreeOne K p : ℝ) * Real.log p) * (idealA K (x / p) - c * (x / p))| := by
        congr 1
        ring
      _ ≤ ((degreeOne K p : ℝ) * Real.log p) * (η * (x / p) + D) := by
        rw [abs_mul, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (ha (x / p) (by positivity)) hw
      _ = _ := by ring
  have he : degreeLog K x / (x * Real.log x) - c * (degreeSum K x / Real.log x) =
      (degreeLog K x - c * x * degreeSum K x) / (x * Real.log x) := by
    field_simp
  rw [he, abs_div, abs_of_pos (mul_pos hx0 hl)]
  refine (div_le_div_of_nonneg_right hraw (mul_pos hx0 hl).le).trans_eq ?_
  field_simp

private theorem moment_error_bound {u w c η ε : ℝ} (hc : 0 < c) (hw : 0 ≤ w)
    (hη : 0 < η) (hηc : η ≤ c / 4) (hε : 4 * η < c * ε)
    (hd : |u - c| ≤ η) (hm : |u - c * w| ≤ η * w + η) :
    |w - 1| < ε := by
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hm
  have hw2 : w ≤ 2 := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [hm₁, hd₂, hηc, mul_le_mul_of_nonneg_right hηc hw]
  have hsmall := mul_le_mul_of_nonneg_left hw2 hη.le
  apply abs_lt.mpr
  constructor
  · apply lt_of_mul_lt_mul_left _ hc.le
    linarith only [hm₂, hd₁, hsmall, hε]
  · apply lt_of_mul_lt_mul_left _ hc.le
    linarith only [hm₁, hd₂, hsmall, hε]

/-- The convolution's leading coefficient cancels against the positive
residue of the Dedekind zeta function. -/
theorem degree_moment
    (h : Tendsto (fun x : ℝ => degreeLog K x / (x * Real.log x)) atTop
      (𝓝 (NumberField.dedekindZeta_residue K)))
    (hc : ∀ x : ℝ, 0 ≤ x → (∑ p ∈ primeThrough x, (degreeOne K p : ℝ) * Real.log p) ≤
      (Module.finrank ℚ K : ℝ) * Real.log 4 * x) :
    Tendsto (fun x : ℝ =>
      (∑ p ∈ primeThrough x, ((degreeOne K p : ℝ) / p) * Real.log p) / Real.log x) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := dedekindZeta_residue K
  let C := (Module.finrank ℚ K : ℝ) * Real.log 4
  have hc0 : 0 < c := dedekindZeta_residue_pos K
  let η := min (c / 4) (c * ε / 8)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηc : η ≤ c / 4 := min_le_left _ _
  have hηε : 4 * η < c * ε := by
    have hsmall : η ≤ c * ε / 8 := min_le_right _ _
    linarith only [hsmall, hη]
  obtain ⟨D, hD, hA⟩ := idealA_approx K hη
  have hlim := (tendsto_const_nhds (x := D * C)).div_atTop Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlim.eventually_lt_const hη,
    (Metric.tendsto_nhds.mp h) η hη] with x hx hs hd
  rw [Real.dist_eq] at hd ⊢
  have hw : 0 ≤ degreeSum K x / Real.log x := by
    refine div_nonneg (sum_nonneg fun p _ => ?_) (Real.log_pos hx).le
    exact mul_nonneg (by positivity) (log_natCast_nonneg p)
  exact moment_error_bound hc0 hw hη hηc hηε hd.le
    ((degreeLog_approx K hx hD hA (hc x (zero_lt_one.trans hx).le)).trans (add_le_add le_rfl hs.le))

end PrimeFactors
end
