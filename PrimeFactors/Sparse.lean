import PrimeFactors.Mean
import PrimeFactors.Weighted

/-!
# Prime sums at the cutoff C X

The qualitative prime-root mean controls the total number of roots,
the reciprocal-weighted sum and its first logarithmic moment.
-/

noncomputable section
namespace PrimeFactors

open Real Filter Topology Finset

/-- Primes at most y, with the upper endpoint included. -/
def primeThrough (y : ℝ) := (range (⌊y⌋₊ + 1)).filter Nat.Prime

theorem mem_primeThrough {p : ℕ} {y : ℝ} (hy : 0 ≤ y) :
    p ∈ primeThrough y ↔ p.Prime ∧ (p : ℝ) ≤ y := by
  rw [primeThrough, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hy, and_comm]

private lemma weights_nonneg (F : Polynomial ℤ) (p : ℕ) : 0 ≤ rootWeight F p :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Pass from a strict to a closed cutoff by sandwiching between C X and 2 C X. -/
private lemma through_limit {f : ℕ → ℝ} {D : ℝ → ℝ} {C L : ℝ}
    (hc : 0 < C) (hf : ∀ p, 0 ≤ f p) (hd : ∀ᶠ X in atTop, 0 ≤ D X)
    (h : ∀ K : ℝ, 0 < K →
      Tendsto (fun X : ℝ => (∑ p ∈ primeBelow (K * X), f p) / D X) atTop (𝓝 L)) :
    Tendsto (fun X : ℝ => (∑ p ∈ primeThrough (C * X), f p) / D X) atTop (𝓝 L) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h C hc) (h (2 * C) (by positivity)) ?_ ?_
  · filter_upwards [hd, eventually_gt_atTop (0 : ℝ)] with X hD hX
    refine div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hf p)) hD
    intro p hp
    obtain ⟨hprime, hlt⟩ := mem_primeBelow.mp hp
    exact (mem_primeThrough (mul_pos hc hX).le).mpr ⟨hprime, hlt.le⟩
  · filter_upwards [hd, eventually_gt_atTop (0 : ℝ)] with X hD hX
    refine div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hf p)) hD
    intro p hp
    obtain ⟨hprime, hle⟩ := (mem_primeThrough (mul_pos hc hX).le).mp hp
    exact mem_primeBelow.mpr ⟨hprime,
      hle.trans_lt (mul_lt_mul_of_pos_right (by linarith) hX)⟩

/-- Multiplying the summation cutoff by a fixed positive constant
does not change a limit normalized by log X. -/
private lemma through_log {f : ℕ → ℝ} {C L : ℝ} (hc : 0 < C) (hf : ∀ p, 0 ≤ f p)
    (h : Tendsto (fun y : ℝ => (∑ p ∈ primeBelow y, f p) / log y) atTop (𝓝 L)) :
    Tendsto (fun X : ℝ => (∑ p ∈ primeThrough (C * X), f p) / log X) atTop (𝓝 L) := by
  refine through_limit hc hf (tendsto_log_atTop.eventually_ge_atTop 0) ?_
  intro K hK
  have hk : Tendsto (fun X : ℝ => K * X) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hK).mpr tendsto_id
  have hratio : Tendsto (fun X : ℝ => log (K * X) / log X) atTop (𝓝 1) := by
    have hr := ((tendsto_const_nhds (x := log K)).div_atTop tendsto_log_atTop).add_const 1
    rw [zero_add] at hr
    refine hr.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    rw [log_mul hK.ne' (zero_lt_one.trans hX).ne', add_div, div_self (log_pos hX).ne']
  have hlim := (h.comp hk).mul hratio
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 1)] with X hX
  exact div_mul_div_cancel₀ (log_pos hX).ne'

private lemma weight_below {w : ℕ → ℝ} (hw : RootMean w) :
    Tendsto (fun y : ℝ => (∑ p ∈ primeBelow y, w p) / log y) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := hw
  have h := (hc.div_atTop tendsto_log_atTop).add
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop)
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply, id_eq, ← add_div, sub_add_cancel]

theorem sparse_weights {F : Polynomial ℤ} {C : ℝ} (hw : RootMean (rootWeight F)) (hc : 0 < C) :
    Tendsto (fun X : ℝ => (∑ p ∈ primeThrough (C * X), rootWeight F p) / log X)
      atTop (𝓝 0) :=
  through_log hc (weights_nonneg F) (weight_below hw)

theorem weighted_through {F : Polynomial ℤ} {C : ℝ} (hw : RootMean (rootWeight F)) (hc : 0 < C) :
    Tendsto (fun X : ℝ => (∑ p ∈ primeThrough (C * X), rootWeight F p * log p) / log X)
      atTop (𝓝 1) :=
  through_log hc (fun p => mul_nonneg (weights_nonneg F p) (log_natCast_nonneg p))
    (weighted_limit hw (weights_nonneg F))

/-- Split at y^a. The primes below that cutoff gain a factor y^(a-1),
while the upper band has limiting weight log(1/a). -/
private lemma root_split (F : Polynomial ℤ) {a y : ℝ} (ha : a < 1) (hy : 1 < y) :
    (∑ p ∈ primeBelow y, (rho F p : ℝ)) / y ≤
      (∑ p ∈ primeBand a 1 y, rootWeight F p) +
      (∑ p ∈ primeBelow y, rootWeight F p) / y ^ (1 - a) := by
  have hy0 := zero_lt_one.trans hy
  have hz : y ^ a ≤ y := (rpow_le_rpow_of_exponent_le hy.le ha.le).trans_eq (rpow_one y)
  have hs : primeBelow (y ^ a) ⊆ primeBelow y :=
    filter_subset_filter _ (range_mono (Nat.ceil_mono hz))
  have hbound (z : ℝ) (s : Finset ℕ) (h : s ⊆ primeBelow z) :
      (∑ p ∈ s, (rho F p : ℝ)) ≤ (∑ p ∈ s, rootWeight F p) * z := by
    rw [sum_mul]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hprime, hlt⟩ := mem_primeBelow.mp (h hp)
    calc
      _ = rootWeight F p * (p : ℝ) :=
        (div_mul_cancel₀ _ (Nat.cast_pos.mpr hprime.pos).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlt.le (weights_nonneg F p)
  rw [← sum_sdiff (f := fun p => (rho F p : ℝ)) hs, add_div, primeBand, rpow_one]
  refine add_le_add ((div_le_iff₀ hy0).mpr (hbound y _ sdiff_subset)) ?_
  rw [rpow_sub hy0, rpow_one, div_div_eq_mul_div]
  refine div_le_div_of_nonneg_right ((hbound _ _ (Subset.refl _)).trans ?_) hy0.le
  exact mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => weights_nonneg F p))
    (rpow_pos_of_pos hy0 _).le

private lemma roots_below {F : Polynomial ℤ} (hw : RootMean (rootWeight F)) :
    Tendsto (fun y : ℝ => (∑ p ∈ primeBelow y, (rho F p : ℝ)) / y) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let a := 1 / (1 + ε / 2)
  have ht : 0 < 1 + ε / 2 := by positivity
  have ha : 0 < a := one_div_pos.mpr ht
  have ha1 : a < 1 := (div_lt_one ht).mpr (by linarith)
  have hlog : log (1 / a) < ε := by
    have he : 1 / a = 1 + ε / 2 := one_div_one_div _
    rw [he]
    exact (log_le_sub_one_of_pos ht).trans_lt (by linarith)
  have hlow : Tendsto (fun y : ℝ => (∑ p ∈ primeBelow y, rootWeight F p) / y ^ (1 - a))
      atTop (𝓝 0) := by
    have htend := (weight_below hw).mul
      (isLittleO_log_rpow_atTop (sub_pos.mpr ha1)).tendsto_div_nhds_zero
    rw [mul_zero] at htend
    refine htend.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    exact div_mul_div_cancel₀ (log_pos hy).ne'
  have hsum := (band_limit hw ha ha1).add hlow
  rw [add_zero] at hsum
  filter_upwards [hsum.eventually_lt_const hlog, eventually_gt_atTop (1 : ℝ)] with y hsum' hy
  have hy0 := zero_lt_one.trans hy
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  exact (root_split F ha1 hy).trans_lt hsum'

/-- The total number of roots at prime moduli through C X is o(X). -/
theorem sparse_roots {F : Polynomial ℤ} {C : ℝ} (hw : RootMean (rootWeight F)) (hc : 0 < C) :
    Tendsto (fun X : ℝ => (∑ p ∈ primeThrough (C * X), (rho F p : ℝ)) / X)
      atTop (𝓝 0) := by
  refine through_limit (D := id) hc (fun p => Nat.cast_nonneg _) (eventually_ge_atTop 0) ?_
  intro K hK
  have hk : Tendsto (fun X : ℝ => K * X) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hK).mpr tendsto_id
  have h := ((roots_below hw).comp hk).const_mul K
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun X => ?_)
  simp only [Function.comp_apply, id_eq, ← mul_div_assoc, mul_div_mul_left _ _ hK.ne']

end PrimeFactors
end
