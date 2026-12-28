import PrimeFactors.Construct

/-!
# The two sets in the final argument of §4

The first set counts each integer only once, independently of how many
admissible pairs divide the polynomial value. The second set records the
large prime factor in Theorem 1.1. Their intersection is allowed.
-/

noncomputable section
namespace PrimeFactors
open Filter Topology Finset Real
open scoped Classical

/-- The set 𝒜 of integers admitting at least one pair from Proposition 2.1. -/
def pairSet (F : Polynomial ℤ) (d : ℕ) (X : ℝ) : Finset ℕ :=
  (window X).filter fun n => (pairs d X (value F n)).Nonempty

/-- The set ℬ of integers in the window with a large prime factor. -/
def goodSet (F : Polynomial ℤ) (d : ℕ) (X : ℝ) : Finset ℕ :=
  (window X).filter fun n => Good (epsilon d) n (value F n)

theorem mem_pairSet {F : Polynomial ℤ} {d n : ℕ} {X : ℝ} (hm : 0 < value F n) :
    n ∈ pairSet F d X ↔ n ∈ window X ∧ ∃ a, admissible d X (value F n) a := by
  simp only [pairSet, mem_filter, Finset.Nonempty, mem_pairs hm]

/-- On the window the normalized pair count is bounded by the indicator
of membership in 𝒜. -/
theorem weight_le_indicator {m d : ℕ} {X : ℝ} (hd : 2 ≤ d) (hx : 1 < X)
    (hm : 0 < m) (hbound : (m : ℝ) ≤ X ^ (d + 1)) :
    weight d X m ≤ if (pairs d X m).Nonempty then (1 : ℝ) else 0 := by
  split
  · exact (div_le_one (cap_pos d)).mpr (pairs_card hd hx hm hbound)
  · next h => simp [weight, not_nonempty_iff_eq_empty.mp h]

/-- For n outside ℬ the baseline and the indicator both contribute.
For n in ℬ only the indicator is needed. -/
theorem indicator_pointwise {d m n : ℕ} {C X : ℝ}
    (hd : 2 ≤ d) (hC : 1 < C) (hx : 1 < X)
    (hcut : log C ≤ delta d * log X) (hn : X < (n : ℝ)) (hn' : (n : ℝ) ≤ 2 * X)
    (hm : 0 < m) (hlo : (d : ℝ) * log X - log C ≤ log m)
    (hhi : log m < (d : ℝ) * log (C * X)) :
    (1 - tau d) * log X * (1 - if Good (epsilon d) n m then (1 : ℝ) else 0) +
      (if (pairs d X m).Nonempty then (1 : ℝ) else 0) * log X ≤
    small m (C * X) + loss d C := by
  let a := if (pairs d X m).Nonempty then (1 : ℝ) else 0
  have ha : 0 ≤ a := by unfold a; split <;> norm_num
  have ha' : a ≤ 1 := by unfold a; split <;> norm_num
  have hit : 0 < a → log (C * X) ≤ small m (C * X) := by
    intro hp
    refine hit_lower hd hx hC hcut hm ?_
    have hnz : (pairs d X m).Nonempty := by
      by_contra he
      simp [a, he] at hp
    exact div_pos (Nat.cast_pos.mpr (card_pos.mpr hnz)) (cap_pos d)
  by_cases hb : Good (epsilon d) n m
  · rw [if_pos hb, sub_self, mul_zero, zero_add]
    have hl : 0 ≤ loss d C := by
      have := epsilon_pos hd
      have := log_pos hC
      have := log_pos (show (1 : ℝ) < 2 by norm_num)
      unfold loss
      positivity
    refine le_add_of_le_of_nonneg ?_ hl
    by_cases h : (pairs d X m).Nonempty
    · rw [if_pos h, one_mul]
      exact (log_le_log (zero_lt_one.trans hx)
        (le_mul_of_one_le_left (zero_lt_one.trans hx).le hC.le)).trans (hit (by simp [a,h]))
    · rw [if_neg h, zero_mul]
      exact small_nonneg _ _
  · have h := pointwise hd hC hx hn hn' hm hlo hhi ha ha' hit
    simpa only [if_neg hb, sub_zero, mul_one, zero_mul, add_zero] using h

/-- The two finite counting inequalities in §4. Keeping the exact window
cardinality avoids rounding the endpoints of (X,2X]. -/
theorem indicator_count {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d)
    (hdeg : F.natDegree = d) :
    ∃ C : ℝ, 1 < C ∧ ∀ᶠ X : ℝ in atTop,
      (∑ n ∈ window X, weight d X (value F n)) ≤ ((pairSet F d X).card : ℝ) ∧
      ((1 - tau d) * (((window X).card : ℝ) - (goodSet F d X).card) +
        (pairSet F d X).card) * log X ≤
      (∑ n ∈ window X, small (value F n) (C * X)) + (window X).card * loss d C := by
  obtain ⟨C, hC, hg⟩ := polynomial_growth F d hd hdeg
  refine ⟨C, hC, ?_⟩
  have hcut := tendsto_log_atTop.eventually_ge_atTop (log C / delta d)
  filter_upwards [hg, hcut, eventually_gt_atTop (1 : ℝ)] with X hgr hlog hx
  have hc : log C ≤ delta d * log X := by
    rw [mul_comm]
    exact (div_le_iff₀ (delta_pos d)).mp hlog
  constructor
  · rw [pairSet, ← sum_boole]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨h₁, h₂⟩ := (mem_window (zero_lt_one.trans hx).le n).mp hn
    obtain ⟨hm, hbound, _⟩ := hgr n h₁ h₂
    exact weight_le_indicator hd hx hm hbound
  · have hpt := fun n (hn : n ∈ window X) => by
      obtain ⟨h₁, h₂⟩ := (mem_window (zero_lt_one.trans hx).le n).mp hn
      obtain ⟨hm, _, hlo, hhi⟩ := hgr n h₁ h₂
      exact indicator_pointwise (m := value F n) hd hC hx hc h₁ h₂ hm hlo hhi
    have h := sum_le_sum (s := window X) hpt
    simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
      mul_one, ← sum_mul, sum_boole] at h
    unfold pairSet goodSet
    convert h using 1
    ring

/-- The first inequality gives #𝒜/X ≥ 8τ + o(1). The second gives
#ℬ/X ≥ #𝒜/X − τ + o(1), where τ = (d−1)ε. -/
theorem indicator_limits {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hm : PairMean F d) (hs : SmallPrimeMean F) :
    ∃ f g : ℝ → ℝ, Tendsto f atTop (𝓝 (8 * tau d)) ∧ Tendsto g atTop (𝓝 (-tau d)) ∧
      ∀ᶠ X : ℝ in atTop, f X ≤ ((pairSet F d X).card : ℝ) / X ∧
        ((pairSet F d X).card : ℝ) / X + g X ≤ ((goodSet F d X).card : ℝ) / X := by
  obtain ⟨C, hC, hc⟩ := indicator_count hd hdeg
  have hK : Tendsto (fun X : ℝ => loss d C / log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have hg := ((window_limit.mul_const (1 - tau d)).sub (hs C hC)).sub (window_limit.mul hK)
  rw [show 1 * (1 - tau d) - 1 - 1 * 0 = -tau d by ring] at hg
  refine ⟨_, _, weight_limit hd hm, hg, ?_⟩
  filter_upwards [hc, eventually_gt_atTop (1 : ℝ)] with X h hx
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  refine ⟨div_le_div_of_nonneg_right h.1 hx0.le, ?_⟩
  have hnonneg := mul_nonneg (mul_nonneg (tau_pos hd).le
    (Nat.cast_nonneg (α := ℝ) (goodSet F d X).card)) hl.le
  field_simp
  rw [mul_comm X C]
  linarith only [h.2, hnonneg]

/-- The final deduction of Theorem 1.1 using the actual indicator of 𝒜. -/
theorem main_indicator {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hm : PairMean F d) (hs : SmallPrimeMean F) : PositiveProportion F d := by
  obtain ⟨f, g, hf, hg, h⟩ := indicator_limits hd hdeg hm hs
  have hlim := (hf.add hg).eventually_const_lt
    (show proportion d < 8 * tau d + -tau d by unfold proportion; linarith [tau_pos hd])
  filter_upwards [hlim, h, eventually_gt_atTop (0 : ℝ)] with X hlow hcount hx
  exact (le_div_iff₀ hx).mp ((hlow.le.trans (add_le_add_right hcount.1 _)).trans hcount.2)

end PrimeFactors
