import PrimeFactors.Constants
import Mathlib.Data.Finset.Powerset

/-! Unordered products of distinct primes in the proof of Proposition 2.1. -/

noncomputable section
namespace PrimeFactors
open Filter Topology Finset

def elementary (s : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ p ∈ t, w p

/-- Mark one element of a (k+1)-set, or choose a k-set and then an extra element. -/
theorem elementary_succ (s : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * elementary s w (k + 1) =
      ∑ t ∈ s.powersetCard k, (∏ p ∈ t, w p) * (∑ q ∈ s \ t, w q) := by
  calc
    _ = ∑ u ∈ s.powersetCard (k + 1), ∑ _q ∈ u, ∏ p ∈ u, w p := by
      rw [elementary, mul_sum]
      refine sum_congr rfl fun u hu => ?_
      rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hu).2, Nat.cast_add, Nat.cast_one]
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_sigma', sum_sigma']
      refine sum_nbij' (fun a => ⟨a.1.erase a.2, a.2⟩)
        (fun a => ⟨insert a.2 a.1, a.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨u,q⟩ h
        simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
        exact ⟨⟨(erase_subset _ _).trans h.1.1, by rw [card_erase_of_mem h.2, h.1.2]; simp⟩,
          h.1.1 h.2, notMem_erase _ _⟩
      · rintro ⟨t,q⟩ h
        simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
        exact ⟨⟨insert_subset h.2.1 h.1.1, by rw [card_insert_of_notMem h.2.2, h.1.2]⟩,
          mem_insert_self ..⟩
      · rintro ⟨u,q⟩ h
        simp only [mem_sigma] at h
        simp only [insert_erase h.2]
      · rintro ⟨t,q⟩ h
        simp only [mem_sigma, mem_sdiff] at h
        simp only [erase_insert h.2.2]
      · rintro ⟨u,q⟩ h
        exact (prod_erase_mul _ _ (mem_sigma.mp h).2).symm

private theorem elementary_bounds (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    (k : ℕ) (M : ℝ) (hM : ∀ p ∈ s, w p ≤ M) :
    elementary s w k * ((∑ p ∈ s, w p) - k * M) ≤ ((k : ℝ) + 1) * elementary s w (k + 1) ∧
    ((k : ℝ) + 1) * elementary s w (k + 1) ≤ elementary s w k * (∑ p ∈ s, w p) := by
  rw [elementary_succ, elementary, sum_mul, sum_mul]
  constructor
  · refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun p _ => hw p)
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ht
    rw [sum_sdiff_eq_sub hsub]
    apply sub_le_sub_left
    rw [← hcard, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p hp => hM p (hsub hp)
  · refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun p _ => hw p)
    rw [sum_sdiff_eq_sub (mem_powersetCard.mp ht).1]
    exact sub_le_self _ (sum_nonneg fun p _ => hw p)

/-- Unordered products of k distinct weights have limit L^k / k! when their
total weight tends to L and each individual weight is uniformly small. -/
theorem elementary_limit (s : ℝ → Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (L : ℝ)
    (hs : Tendsto (fun X => ∑ p ∈ s X, w p) atTop (𝓝 L))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ p ∈ s X, w p ≤ ε) (k : ℕ) :
    Tendsto (fun X => elementary (s X) w k) atTop (𝓝 (L ^ k / (k.factorial : ℝ))) := by
  -- Adjoining zero handles empty prime intervals.
  let M (X : ℝ) := (insert 0 ((s X).image w)).max' (insert_nonempty ..)
  have hM (X : ℝ) (p : ℕ) (hp : p ∈ s X) : w p ≤ M X :=
    le_max' _ _ (mem_insert_of_mem (mem_image_of_mem w hp))
  have hlim : Tendsto M atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun X => ha.trans_le (le_max' _ _ (mem_insert_self ..))
    · intro a ha
      filter_upwards [hsmall (a / 2) (half_pos ha)] with X h
      refine lt_of_le_of_lt (max'_le _ _ _ ?_) (half_lt_self ha)
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact (half_pos ha).le
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
        exact h p hp
  induction k with
  | zero => simp [elementary, powersetCard_zero]
  | succ k ih =>
    have hlow : Tendsto (fun X => elementary (s X) w k *
        ((∑ p ∈ s X, w p) - k * M X)) atTop (𝓝 (L ^ k / (k.factorial : ℝ) * L)) := by
      simpa only [mul_zero, sub_zero] using
        ih.mul (hs.sub ((tendsto_const_nhds (x := (k : ℝ))).mul hlim))
    have hstep : Tendsto (fun X => ((k : ℝ) + 1) * elementary (s X) w (k + 1))
        atTop (𝓝 (L ^ k / (k.factorial : ℝ) * L)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlow (ih.mul hs)
        (fun X => (elementary_bounds _ w hw k _ (hM X)).1)
        (fun X => (elementary_bounds _ w hw k _ (hM X)).2)
    convert hstep.div_const ((k : ℝ) + 1) using 1
    · funext X
      field_simp
    · rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      congr 1
      field_simp

end PrimeFactors
end
