import PrimeFactors.Powers
import PrimeFactors.MomentBands
import PrimeFactors.Lifting

/-! §4. Derive the small-prime logarithmic mean from the same prime root
sum used in Proposition 2.1. -/
noncomputable section
namespace PrimeFactors
open Filter Topology Real Finset

theorem small_error {d : ℕ} {F : Polynomial ℤ} {A C X : ℝ} (hd : 2 ≤ d)
    (hC : 1 < C) (hc : C ≤ X) (hA : 0 < A)
    (hlift : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → (rho F (p^k) : ℝ) ≤ A * (rho F p : ℝ))
    (hg : ∀ n ∈ window X, 0 < value F n ∧ (value F n : ℝ) ≤ X^(d+1)) :
    |(∑ n ∈ window X, small (value F n) (C*X)) / (X * log X) -
       (∑ p ∈ primeThrough (C*X), rootWeight F p * log p) / log X| ≤
    A * ((∑ p ∈ primeThrough (C*X), rootWeight F p) / log X) +
    ((3 + 3*A) * ((d : ℝ) + 1)) * ((∑ p ∈ primeThrough (C*X), (rho F p : ℝ)) / X) := by
  have hx := hC.trans_le hc
  have hx0 := zero_lt_one.trans hx
  have hcx := zero_lt_one.trans hC
  have hl := log_pos hx
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (X^(d+1)) (show (1 : ℝ) < 2 by norm_num)
  have hk : 1 ≤ K := by
    by_contra! h
    rw [show K = 0 by omega, pow_zero] at hK
    exact (one_le_pow₀ hx.le).not_gt hK
  have hsub (n : ℕ) (hn : n ∈ window X) : 0 < value F n ∧ value F n < 2^K := by
    refine ⟨(hg n hn).1, ?_⟩
    exact_mod_cast ((hg n hn).2.trans_lt hK)
  let H := ((d : ℝ) + 1) * log X
  have hlog (n : ℕ) (hn : n ∈ window X) : 0 < value F n ∧ log (value F n) ≤ H := by
    obtain ⟨h0,h1⟩ := hg n hn
    have h := log_le_log (Nat.cast_pos.mpr h0) h1
    rw [log_pow, Nat.cast_succ] at h
    exact ⟨h0,h⟩
  have hprime (p : ℕ) (hp : p ∈ primeThrough (C*X)) :
      |(∑ k ∈ Icc 1 K, hits F (p^k) X * log p) - X * (rootWeight F p * log p)| ≤
        A * X * rootWeight F p + (3 + 3*A) * H * (rho F p : ℝ) := by
    obtain ⟨hpp,hpb⟩ := (mem_primeThrough (by positivity)).mp hp
    apply prime_error hpp hx hk _ hA (hlift p hpp) hlog
    have hpx := log_le_log (Nat.cast_pos.mpr hpp.pos) (hpb.trans
      (mul_le_mul_of_nonneg_right hc hx0.le))
    rw [log_mul hx0.ne' hx0.ne'] at hpx
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    unfold H
    nlinarith
  have hs := sum_le_sum hprime
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  have hs' := (abs_sum_le_sum_abs _ _).trans hs
  rw [sum_sub_distrib, ← mul_sum] at hs'
  rw [small_sum_eq F X (C*X) K hsub]
  rw [← mul_div_mul_left (∑ p ∈ primeThrough (C*X), rootWeight F p * log p)
    (log X) hx0.ne', ← sub_div, abs_div, abs_of_pos (mul_pos hx0 hl)]
  refine (div_le_div_of_nonneg_right hs' (mul_pos hx0 hl).le).trans_eq ?_
  unfold H
  field_simp

/-- The logarithmic mean now uses only the first prime moment and the hypotheses
on the polynomial. No assumption about the distribution of prime powers. -/
theorem smallMean_of_firstMoment {d : ℕ} {F : Polynomial ℤ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hw : FirstMoment (rootWeight F)) : SmallPrimeMean F := by
  intro C hC
  have hc := zero_lt_one.trans hC
  obtain ⟨A,hA,hlift⟩ := root_lifting F hirr
  obtain ⟨_,_,hgr⟩ := polynomial_growth F d hd hdeg
  have herr := ((sparse_weights_of_moment hw hc).const_mul A).add
    ((sparse_roots_of_moment hw hc).const_mul ((3 + 3*A) * ((d : ℝ)+1)))
  rw [mul_zero,mul_zero,zero_add] at herr
  have ht : Tendsto (fun X => (∑ n ∈ window X, small (value F n) (C*X)) / (X * log X) -
        (∑ p ∈ primeThrough (C*X), rootWeight F p * log p) / log X) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ herr
    filter_upwards [hgr,eventually_ge_atTop C] with X hg hX
    refine small_error hd hC hX hA hlift ?_
    intro n hn
    obtain ⟨hn₁,hn₂⟩ := (mem_window (hc.le.trans hX) n).mp hn
    obtain ⟨hp,hu,_⟩ := hg n hn₁ hn₂
    exact ⟨hp,hu⟩
  simpa only [sub_add_cancel,zero_add] using ht.add (weighted_through_of_moment hw hc)

/-- The logarithmic mean now uses only the root mean and the hypotheses
on the polynomial. No assumption about the distribution of prime powers. -/
theorem smallMean_of_rootMean {d : ℕ} {F : Polynomial ℤ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hw : RootMean (rootWeight F)) : SmallPrimeMean F := by
  apply smallMean_of_firstMoment hd hdeg hirr
  unfold FirstMoment
  simpa only [one_mul] using weighted_through hw (show (0:ℝ) < 1 by norm_num)

/-- Theorem 1.1 now has two remaining analytic inputs. -/
theorem main_of_root_and_rectangle {d : ℕ} {F : Polynomial ℤ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hw : RootMean (rootWeight F)) (hr : RectangleError F d) :
    PositiveProportion F d :=
  positiveProportion_of_estimates hd hdeg hw hr (smallMean_of_rootMean hd hdeg hirr hw)

end PrimeFactors
