import PrimeFactors.Mertens

/-!
# The repeated-prime error in Proposition 2.1

Appending a final entry either preserves distinctness or marks an entry
already chosen. Removing the marked entry replaces its weight by a
square. The induction counts all possible pairs of equal positions.
-/

noncomputable section
namespace PrimeFactors
open Filter Topology Real Finset

private theorem mark_duplicate (s : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) :
    (∑ u ∈ s.powersetCard (k+1), (∏ p ∈ u, w p) * (∑ q ∈ u, w q)) =
      ∑ t ∈ s.powersetCard k, (∏ p ∈ t, w p) * (∑ q ∈ s \ t, w q ^ 2) := by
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
    simp only [mem_sigma] at h
    simp only [sq, ← mul_assoc, prod_erase_mul _ _ h.2]

private theorem append_duplicate (s : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) :
    (∑ p ∈ s, w p) * elementary s w k - ((k : ℝ)+1) * elementary s w (k+1) =
    ∑ t ∈ s.powersetCard k, (∏ p ∈ t, w p) * (∑ q ∈ t, w q) := by
  rw [elementary_succ, elementary, mul_comm, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [← mul_sub, sum_sdiff_eq_sub (mem_powersetCard.mp ht).1, sub_sub_cancel]

private theorem distinct_le_all (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (k : ℕ) :
    (k.factorial : ℝ) * elementary s w k ≤ (∑ p ∈ s, w p) ^ k := by
  induction k with
  | zero => simp [elementary, powersetCard_zero]
  | succ k ih =>
    have hs := sum_nonneg (s := s) (fun p _ => hw p)
    have h : ((k : ℝ)+1) * elementary s w (k+1) ≤ (∑ p ∈ s, w p) * elementary s w k := by
      rw [← sub_nonneg, append_duplicate]
      exact sum_nonneg fun t _ => mul_nonneg (prod_nonneg fun p _ => hw p)
        (sum_nonneg fun p _ => hw p)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k.factorial),
      mul_le_mul_of_nonneg_left ih hs]

/-- The numerator of the error from replacing the unordered products
of k distinct weights by the k-th power of their sum divided by k!. -/
def duplicateError (s : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ p ∈ s, w p) ^ k - (k.factorial : ℝ) * elementary s w k

private theorem duplicate_step (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (k : ℕ) :
    duplicateError s w (k+2) ≤
      (∑ p ∈ s, w p) * duplicateError s w (k+1) +
      ((k : ℝ)+1) * (∑ p ∈ s, w p ^ 2) * (∑ p ∈ s, w p) ^ k := by
  have h := append_duplicate s w (k+1)
  rw [mark_duplicate] at h
  have h' : (∑ t ∈ s.powersetCard k, (∏ p ∈ t, w p) * (∑ q ∈ s \ t, w q ^ 2)) ≤
      elementary s w k * (∑ p ∈ s, w p ^ 2) := by
    rw [elementary, sum_mul]
    refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun p _ => hw p)
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun p _ _ => sq_nonneg _
  have h₁ := mul_le_mul_of_nonneg_left (h.le.trans h')
    (Nat.cast_nonneg (α := ℝ) (k+1).factorial)
  have h₂ := mul_le_mul_of_nonneg_left (distinct_le_all s w hw k)
    (show 0 ≤ ((k : ℝ)+1) * (∑ p ∈ s, w p ^ 2) by positivity)
  rw [duplicateError, duplicateError, pow_succ _ (k+1), Nat.factorial_succ (k+1)]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h₁ ⊢
  linarith only [h₁,h₂]

/-- The exact binomial coefficient in §4, valid for all nonnegative weights. -/
theorem duplicate_error (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (k : ℕ) :
    0 ≤ duplicateError s w k ∧
    duplicateError s w k ≤ (k.choose 2 : ℝ) *
      (∑ p ∈ s, w p ^ 2) * (∑ p ∈ s, w p) ^ (k-2) := by
  refine ⟨sub_nonneg.mpr (distinct_le_all s w hw k), ?_⟩
  induction k with
  | zero => simp [duplicateError, elementary]
  | succ k ih =>
    cases k with
    | zero =>
      have h := elementary_succ s w 0
      simp only [Nat.cast_zero, zero_add, one_mul, powersetCard_zero, sum_singleton,
        prod_empty, sdiff_empty] at h
      simp [duplicateError, h]
    | succ k =>
      refine (duplicate_step s w hw k).trans ?_
      have hs := sum_nonneg (s := s) (fun p _ => hw p)
      refine (add_le_add_right (mul_le_mul_of_nonneg_left ih hs) _).trans_eq ?_
      rw [Nat.choose_succ_succ' (k+1) 1, Nat.choose_one_right]
      push_cast
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring

/-- Exact finite collision estimate for the weights from Proposition 2.1. -/
theorem prime_duplicate_error (F : Polynomial ℤ) (d : ℕ) (X : ℝ) :
    let s := primeBand (lowerExp d) (upperExp d) X
    let w := rootWeight F
    0 ≤ (∑ p ∈ s, w p) ^ width d - ((width d).factorial : ℝ) * elementary s w (width d) ∧
    (∑ p ∈ s, w p) ^ width d - ((width d).factorial : ℝ) * elementary s w (width d) ≤
      ((width d).choose 2 : ℝ) * (∑ p ∈ s, w p ^ 2) * (∑ p ∈ s, w p) ^ (d * (d-1)) := by
  simpa only [duplicateError, width, Nat.add_sub_cancel] using
    duplicate_error (primeBand (lowerExp d) (upperExp d) X) (rootWeight F)
      (fun p => by unfold rootWeight; positivity) (width d)

variable {F : Polynomial ℤ} {d : ℕ}

private theorem band_log_lt_one (d : ℕ) : log (upperExp d / lowerExp d) < 1 := by
  have hs := scale_pos_cast d
  have hδ := delta_pos d
  rw [upperExp, lowerExp, div_div_div_cancel_right₀ hs.ne']
  apply (log_le_sub_one_of_pos (by positivity)).trans_lt
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
  linarith

/-- The estimate is uniform once X is large enough for the total weight
to be at most one and for all primes in the band to exceed |lc F|. -/
theorem prime_duplicate_bound_of_band (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hband : Tendsto
      (fun X : ℝ => ∑ p ∈ primeBand (lowerExp d) (upperExp d) X, rootWeight F p)
      atTop (𝓝 (log (upperExp d / lowerExp d)))) :
    ∀ᶠ X : ℝ in atTop,
      let s := primeBand (lowerExp d) (upperExp d) X
      let w := rootWeight F
      ((width d).choose 2 : ℝ) * (∑ p ∈ s, w p ^ 2) * (∑ p ∈ s, w p) ^ (d * (d-1)) ≤
        ((width d).choose 2 : ℝ) * d / X ^ lowerExp d := by
  have hs := scale_pos_cast d
  have hδ := delta_pos d
  have ha : 0 < lowerExp d := by unfold lowerExp; positivity
  have hF : F ≠ 0 := by
    intro he
    rw [he, Polynomial.natDegree_zero] at hdeg
    omega
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop ha).eventually (eventually_gt_atTop (F.leadingCoeff.natAbs : ℝ)),
    hband.eventually_lt_const (band_log_lt_one d)] with X hx hlarge hsum
  let s := primeBand (lowerExp d) (upperExp d) X
  let w := rootWeight F
  have hw (p : ℕ) : 0 ≤ w p := by unfold w rootWeight; positivity
  have hmax (p : ℕ) (hp : p ∈ s) : w p ≤ (d : ℝ) / X ^ lowerExp d := by
    obtain ⟨hpp,hlo,_⟩ := mem_primeBand.mp hp
    have hr := rho_large_prime hF hpp (Nat.cast_lt.mp (hlarge.trans_le hlo))
    rw [hdeg] at hr
    exact div_le_div₀ (by positivity) (Nat.cast_le.mpr hr) (by positivity) hlo
  have hsq : (∑ p ∈ s, w p ^ 2) ≤ (d : ℝ) / X ^ lowerExp d := by
    calc
      _ ≤ ∑ p ∈ s, (d : ℝ) / X ^ lowerExp d * w p := by
        refine sum_le_sum fun p hp => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hmax p hp) (hw p)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) hsum.le
  have hp : (∑ p ∈ s, w p) ^ (d * (d-1)) ≤ 1 :=
    pow_le_one₀ (sum_nonneg fun p _ => hw p) hsum.le
  refine (mul_le_of_le_one_right (by positivity) hp).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- The implied constant in the repeated-prime error is at most d * (w choose 2).
The threshold may depend on the polynomial. -/
theorem prime_duplicate_bound (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    ∀ᶠ X : ℝ in atTop,
      let s := primeBand (lowerExp d) (upperExp d) X
      let w := rootWeight F
      0 ≤ (∑ p ∈ s, w p) ^ width d - ((width d).factorial : ℝ) * elementary s w (width d) ∧
      (∑ p ∈ s, w p) ^ width d - ((width d).factorial : ℝ) * elementary s w (width d) ≤
        ((width d).choose 2 : ℝ) * d / X ^ lowerExp d := by
  have hs := scale_pos_cast d
  have hδ := delta_pos d
  have ha : 0 < lowerExp d := by unfold lowerExp; positivity
  have hab : lowerExp d < upperExp d := div_lt_div_of_pos_right (by linarith) hs
  filter_upwards [prime_duplicate_bound_of_band hd hdeg (prime_band_asymptotic hirr ha hab)]
    with X h
  exact ⟨(prime_duplicate_error F d X).1, (prime_duplicate_error F d X).2.trans h⟩

/-- The same estimate in big-O notation, with the constant retained. -/
theorem prime_duplicate_isBigOWith (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    Asymptotics.IsBigOWith (((width d).choose 2 : ℝ) * d) atTop
      (fun X : ℝ => duplicateError (primeBand (lowerExp d) (upperExp d) X)
        (rootWeight F) (width d))
      (fun X : ℝ => X ^ (-lowerExp d)) := by
  apply Asymptotics.IsBigOWith.of_bound
  filter_upwards [prime_duplicate_bound hd hdeg hirr, eventually_gt_atTop (0 : ℝ)] with X he hx
  rw [duplicateError, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg he.1,
    abs_of_pos (rpow_pos_of_pos hx _), rpow_neg hx.le, ← div_eq_mul_inv]
  exact he.2

/-- Deduce the limit for the unordered products directly from the error
bound above and the limiting first moment in the prime band. -/
theorem elementary_limit_from_duplicates (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hband : Tendsto
      (fun X : ℝ => ∑ p ∈ primeBand (lowerExp d) (upperExp d) X, rootWeight F p)
      atTop (𝓝 (log (upperExp d / lowerExp d)))) :
    Tendsto (fun X => elementary (primeBand (lowerExp d) (upperExp d) X)
      (rootWeight F) (width d)) atTop
      (𝓝 (log (upperExp d / lowerExp d) ^ width d / (width d).factorial)) := by
  have hs := scale_pos_cast d
  have hδ := delta_pos d
  have ha : 0 < lowerExp d := by unfold lowerExp; positivity
  have hz := (tendsto_const_nhds (x := ((width d).choose 2 : ℝ) * d)).div_atTop
    (tendsto_rpow_atTop ha)
  have he : Tendsto (fun X : ℝ => duplicateError (primeBand (lowerExp d) (upperExp d) X)
      (rootWeight F) (width d)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun X => (prime_duplicate_error F d X).1) ?_ hz
    filter_upwards [prime_duplicate_bound_of_band hd hdeg hband] with X h
    exact (prime_duplicate_error F d X).2.trans h
  have h := ((hband.pow (width d)).sub he).div_const ((width d).factorial : ℝ)
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun X => ?_)
  simp only [duplicateError, sub_sub_cancel]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')

/-- The local mass limit using the collision estimate. Both the ideal count
and the quantitative Ford–Qian input give the band convergence used here. -/
theorem localMass_limit_from_duplicates (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hband : ∀ {a b : ℝ}, 0 < a → a < b →
      Tendsto (fun X : ℝ => ∑ p ∈ primeBand a b X, rootWeight F p) atTop (𝓝 (log (b / a)))) :
    Tendsto (localMass F d) atTop (𝓝 (meanCoeff d)) := by
  have hs := scale_pos_cast d
  have hδ := delta_pos d
  have ha : 0 < lowerExp d := by unfold lowerExp; positivity
  have hab : lowerExp d < upperExp d := div_lt_div_of_pos_right (by linarith) hs
  have hc : 0 < 2 * (d : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  have hp := hband (mul_pos hc ha) (mul_lt_mul_of_pos_left hab hc)
  rw [mul_div_mul_left _ _ hc.ne'] at hp
  have h := hp.mul (elementary_limit_from_duplicates hd hdeg (hband ha hab))
  have hr : upperExp d / lowerExp d = (1 + 2 * delta d) / (1 + delta d) :=
    div_div_div_cancel_right₀ hs.ne' _ _
  rw [hr, ← mul_div_assoc, ← pow_succ'] at h
  exact h

end PrimeFactors
