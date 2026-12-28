import PrimeFactors.Rows

/-!
# Row bounds with exceptional moduli

Apply Cauchy–Schwarz only after removing the exceptional indices. Their
contribution is bounded by their number times the length of the interval.
-/
noncomputable section
namespace PrimeFactors
open Finset Real
open scoped ComplexConjugate

private theorem saving_le_twentieth (d : ℕ) : saving d ≤ 1 / 20 := by
  have hs := scale_pos_cast d
  have hp : 1 ≤ (4 : ℝ) ^ width d := one_le_pow₀ (by norm_num)
  unfold saving delta denom
  field_simp
  linarith

private def restricted_total (r : Row) (B : ℝ) (s : ℕ → Finset RootPair) : ℂ :=
  ∑ c ∈ r.classes, ∑ t ∈ correlationInterval B, r.A c t * ∑ i ∈ s c, r.V i t

private theorem restricted_total_bound {B Y C D : ℝ} {d : ℕ} {r : Row}
    (s : ℕ → Finset RootPair) (hs : ∀ c, s c ⊆ r.indices c)
    (hB : 1 ≤ B) (hY : 0 ≤ Y) (hC : 1 ≤ C) (hD : 0 ≤ D)
    (hb : r.bounds d B Y C RationalData)
    (hgood : ∀ c ∈ r.classes, ∀ i ∈ s c, ∀ j ∈ s c, i.1 ≠ j.1 →
      ‖∑ t ∈ correlationInterval B, r.V i t * conj (r.V j t)‖ ≤
        D * B ^ (1 - 16 * (scale d : ℝ) * delta d)) :
    ‖restricted_total r B s‖ ≤ 2 * (5 + C + D) ^ 3 * B * Y / B ^ saving d := by
  obtain ⟨hm, hn, hA, hV, hR, _⟩ := hb
  have hB0 := zero_lt_one.trans_le hB
  have hC0 := zero_le_one.trans hC
  have hT : 0 ≤ D * B ^ (1 - 16 * (scale d : ℝ) * delta d) := by positivity
  have hn' : (∑ c ∈ r.classes, ((s c).card : ℝ)) ≤ C * Y :=
    (sum_le_sum fun c _ => Nat.cast_le.mpr (card_le_card (hs c))).trans hn
  have hV' (c) (hc : c ∈ r.classes) (i) (hi : i ∈ s c) := hV c hc i (hs c hi)
  have hR' (c) (hc : c ∈ r.classes) (i) (hi : i ∈ s c) :
      (((s c).filter fun j => j.1 = i.1).card : ℝ) ≤ C :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hs c)))).trans
      (hR c hc i (hs c hi))
  have hcl := residue_class_bound r.classes s Prod.fst (correlationInterval B)
    r.A r.V C _ (C * Y) hC0 hT hn' hA hV' hR' hgood
  have hcc : C ≤ 5 + C + D := by linarith
  have hc5 : 5 ≤ 5 + C + D := by linarith
  have hdd : D ≤ 5 + C + D := by linarith
  refine (norm_sum_le _ _).trans (hcl.trans ?_)
  apply residue_class_saving (by positivity) hC0 hT hB hY (hC.trans hcc)
    (saving_bounds d).1.le (saving_bounds d).2
  · exact (correlationInterval_card hB).trans (mul_le_mul_of_nonneg_right hc5 hB0.le)
  · exact hm.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcc hY) (by positivity))
  · exact mul_le_mul_of_nonneg_right hcc hY
  · exact hcc
  · rw [show 4 * saving d = 16 * (scale d : ℝ) * delta d by unfold saving; ring]
    exact mul_le_mul_of_nonneg_right hdd (by positivity)

private theorem exceptional_total_bound {B Y C E : ℝ} {d : ℕ} {r : Row}
    (s : ℕ → Finset RootPair) (hs : ∀ c, s c ⊆ r.indices c)
    (hB : 1 ≤ B) (hY : 0 ≤ Y) (hE : 0 ≤ E)
    (hb : r.bounds d B Y C RationalData)
    (hex : (∑ c ∈ r.classes, ((s c).card : ℝ)) ≤ E * Y / B ^ (0.08 : ℝ)) :
    ‖restricted_total r B s‖ ≤ 5 * E * B * Y / B ^ saving d := by
  obtain ⟨_, _, hA, hV, _, _⟩ := hb
  have hB0 := zero_lt_one.trans_le hB
  have hsingle (c : ℕ) (hc : c ∈ r.classes) (t : ℤ) (ht : t ∈ correlationInterval B) :
      ‖r.A c t * ∑ i ∈ s c, r.V i t‖ ≤ ((s c).card : ℝ) := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hA c hc t ht)).trans ?_
    have h : ‖∑ i ∈ s c, r.V i t‖ ≤ ∑ _i ∈ s c, (1 : ℝ) :=
      norm_sum_le_of_le _ fun i hi => hV c hc i (hs c hi) t ht
    simpa using h
  calc
    _ ≤ ∑ c ∈ r.classes, ∑ _t ∈ correlationInterval B, ((s c).card : ℝ) :=
      norm_sum_le_of_le _ fun c hc => norm_sum_le_of_le _ (hsingle c hc)
    _ = ((correlationInterval B).card : ℝ) * ∑ c ∈ r.classes, ((s c).card : ℝ) := by
      simp only [sum_const, nsmul_eq_mul, mul_sum]
    _ ≤ 5 * B * (E * Y / B ^ (0.08 : ℝ)) :=
      mul_le_mul (correlationInterval_card hB) hex
        (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
    _ = 5 * E * B * Y / B ^ (0.08 : ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (rpow_le_rpow_of_exponent_le hB ((saving_le_twentieth d).trans (by norm_num)))

/-- Only pairs of retained indices with distinct moduli require a correlation
bound. Exceptional incidences are counted before applying Cauchy–Schwarz. -/
theorem light_row_bound {B Y C D E : ℝ} {d : ℕ} {r : Row}
    (P : RootPair → Prop) [DecidablePred P]
    (hB : 1 ≤ B) (hY : 0 ≤ Y) (hC : 1 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hb : r.bounds d B Y C RationalData)
    (hex : (∑ c ∈ r.classes, (((r.indices c).filter fun i => ¬ P i).card : ℝ)) ≤
      E * Y / B ^ (0.08 : ℝ))
    (hgood : ∀ c ∈ r.classes, ∀ i ∈ r.indices c, P i → ∀ j ∈ r.indices c, P j →
      i.1 ≠ j.1 → ‖∑ t ∈ correlationInterval B, r.V i t * conj (r.V j t)‖ ≤
        D * B ^ (1 - 16 * (scale d : ℝ) * delta d)) :
    ‖r.total B‖ ≤ 2 * (5 + C + D + E) ^ 3 * B * Y / B ^ saving d := by
  let S (c : ℕ) := (r.indices c).filter P
  let T (c : ℕ) := (r.indices c).filter fun i => ¬ P i
  have he : r.total B = restricted_total r B S + restricted_total r B T := by
    unfold Row.total restricted_total
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    unfold S T
    rw [← mul_add, sum_filter_add_sum_filter_not]
  have hS := restricted_total_bound S (fun _ => filter_subset _ _) hB hY hC hD hb
    (fun c hc i hi j hj => hgood c hc i (mem_filter.mp hi).1 (mem_filter.mp hi).2
      j (mem_filter.mp hj).1 (mem_filter.mp hj).2)
  have hT := exceptional_total_bound T (fun _ => filter_subset _ _) hB hY hE hb hex
  let K := 5 + C + D
  have hK : 5 ≤ K := by unfold K; linarith
  have hK0 : 0 ≤ K := by linarith
  have hcoeff : 2 * K ^ 3 + 5 * E ≤ 2 * (K + E) ^ 3 := by
    have h : 0 ≤ 6 * K ^ 2 - 5 := by nlinarith
    linarith only [mul_nonneg h hE, show 0 ≤ K * E ^ 2 by positivity,
      show 0 ≤ E ^ 3 by positivity]
  have hB0 := zero_lt_one.trans_le hB
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add hS hT).trans ?_)
  rw [← add_div, ← add_mul, ← add_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hB0.le) hY)
    (by positivity)

end PrimeFactors
