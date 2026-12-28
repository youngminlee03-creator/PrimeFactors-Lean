import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From correlations to the sum over residue classes in Lemma 2.2

An index i represents a pair (Q,r), and q i is its modulus Q.
The bound R controls the number of roots for one modulus. The input L
bounds the correlations for two distinct moduli as in Lemma 3.4.
-/

noncomputable section
namespace PrimeFactors
open Finset
open scoped ComplexConjugate

variable {ι κ : Type*}

/-- Apply Cauchy–Schwarz in u and expand the second moment before
taking absolute values. This retains cancellation within each correlation. -/
theorem correlation_cauchy (s : Finset ι) (t : Finset ℤ) (A : ℤ → ℂ) (V : ι → ℤ → ℂ)
    (hA : ∀ u ∈ t, ‖A u‖ ≤ 1) :
    ‖∑ u ∈ t, A u * ∑ i ∈ s, V i u‖ ^ 2 ≤
      (t.card : ℝ) * ∑ i ∈ s, ∑ j ∈ s, ‖∑ u ∈ t, V i u * conj (V j u)‖ := by
  have hnorm : ‖∑ u ∈ t, A u * ∑ i ∈ s, V i u‖ ≤ ∑ u ∈ t, ‖∑ i ∈ s, V i u‖ := by
    refine norm_sum_le_of_le t fun u hu => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hA u hu)
  have hexpand : ((∑ u ∈ t, ‖∑ i ∈ s, V i u‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ u ∈ t, V i u * conj (V j u) := by
    simp_rw [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  calc
    _ ≤ (∑ u ∈ t, ‖∑ i ∈ s, V i u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (t.card : ℝ) * ∑ u ∈ t, ‖∑ i ∈ s, V i u‖ ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℝ)) (fun u => ‖∑ i ∈ s, V i u‖)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hpos : 0 ≤ ∑ u ∈ t, ‖∑ i ∈ s, V i u‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      rw [← Complex.norm_of_nonneg hpos, hexpand]
      exact norm_sum_le_of_le s fun i _ => norm_sum_le _ _

/-- The finite bound for one residue class. Equal moduli include all root
pairs for that modulus, even when the two roots are distinct. -/
theorem correlation_bound (s : Finset ι) (q : ι → ℕ) (t : Finset ℤ)
    (A : ℤ → ℂ) (V : ι → ℤ → ℂ) (R L : ℝ) (hL : 0 ≤ L)
    (hA : ∀ u ∈ t, ‖A u‖ ≤ 1) (hV : ∀ i ∈ s, ∀ u ∈ t, ‖V i u‖ ≤ 1)
    (hR : ∀ i ∈ s, ((s.filter fun j => q j = q i).card : ℝ) ≤ R)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, q i ≠ q j → ‖∑ u ∈ t, V i u * conj (V j u)‖ ≤ L) :
    ‖∑ u ∈ t, A u * ∑ i ∈ s, V i u‖ ^ 2 ≤
      (t.card : ℝ) * (s.card * R * t.card + (s.card : ℝ) ^ 2 * L) := by
  have hdiag (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      ‖∑ u ∈ t, V i u * conj (V j u)‖ ≤ (t.card : ℝ) := by
    calc
      _ ≤ ∑ _u ∈ t, (1 : ℝ) := by
        refine norm_sum_le_of_le t fun u hu => ?_
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_one₀ (hV i hi u hu) (norm_nonneg _) (hV j hj u hu)
      _ = _ := by simp
  apply (correlation_cauchy s t A V hA).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ((if q j = q i then (1 : ℝ) else 0) * t.card + L) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      by_cases h : q j = q i
      · rw [if_pos h, one_mul]
        exact le_add_of_le_of_nonneg (hdiag i hi j hj) hL
      · rw [if_neg h, zero_mul, zero_add]
        exact hoff i hi j hj (Ne.symm h)
    _ ≤ ∑ _i ∈ s, (R * t.card + s.card * L) := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_add_distrib, ← sum_mul, sum_boole, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hR i hi) (Nat.cast_nonneg _)) le_rfl
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- Sum the square-root estimate over residue classes. Cauchy–Schwarz
across classes only requires a bound N on the total number of indices.
With t of size O(B), at most aD classes, bounded R and N = O(Y),
the two contributions are O(B √(aDY)) and O(Y √(BL)). -/
theorem residue_class_bound (classes : Finset κ) (indices : κ → Finset ι)
    (q : ι → ℕ) (t : Finset ℤ) (A : κ → ℤ → ℂ) (V : ι → ℤ → ℂ)
    (R L N : ℝ) (hR0 : 0 ≤ R) (hL : 0 ≤ L)
    (hN : (∑ c ∈ classes, ((indices c).card : ℝ)) ≤ N)
    (hA : ∀ c ∈ classes, ∀ u ∈ t, ‖A c u‖ ≤ 1)
    (hV : ∀ c ∈ classes, ∀ i ∈ indices c, ∀ u ∈ t, ‖V i u‖ ≤ 1)
    (hR : ∀ c ∈ classes, ∀ i ∈ indices c,
      (((indices c).filter fun j => q j = q i).card : ℝ) ≤ R)
    (hoff : ∀ c ∈ classes, ∀ i ∈ indices c, ∀ j ∈ indices c,
      q i ≠ q j → ‖∑ u ∈ t, V i u * conj (V j u)‖ ≤ L) :
    (∑ c ∈ classes, ‖∑ u ∈ t, A c u * ∑ i ∈ indices c, V i u‖) ≤
      t.card * Real.sqrt (classes.card * R * N) + N * Real.sqrt (t.card * L) := by
  have hsingle (c : κ) (hc : c ∈ classes) :
      ‖∑ u ∈ t, A c u * ∑ i ∈ indices c, V i u‖ ≤
        t.card * Real.sqrt (R * (indices c).card) +
        (indices c).card * Real.sqrt (t.card * L) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    apply (correlation_bound (indices c) q t (A c) V R L hL (hA c hc)
      (hV c hc) (hR c hc) (hoff c hc)).trans
    calc
      _ = (t.card * Real.sqrt (R * (indices c).card)) ^ 2 +
          ((indices c).card * Real.sqrt (t.card * L)) ^ 2 := by
        rw [mul_pow, mul_pow ((indices c).card : ℝ), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
        ring
      _ ≤ _ := by
        rw [add_sq]
        exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl
  have hsum : (∑ c ∈ classes, Real.sqrt (R * (indices c).card)) ≤
      Real.sqrt (classes.card * R * N) := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ ≤ (classes.card : ℝ) * ∑ c ∈ classes, (Real.sqrt (R * (indices c).card)) ^ 2 := by
        simpa using sum_mul_sq_le_sq_mul_sq classes (fun _ => (1 : ℝ))
          (fun c => Real.sqrt (R * (indices c).card))
      _ = (classes.card : ℝ) * (R * ∑ c ∈ classes, ((indices c).card : ℝ)) := by
        rw [mul_sum classes _ R]
        exact congrArg _ (sum_congr rfl fun c _ => Real.sq_sqrt (by positivity))
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hN (by positivity)
  apply (sum_le_sum hsingle).trans
  rw [sum_add_distrib, ← mul_sum, ← sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg _))

/-- The saving in Lemma 2.2 follows on taking a = 4(d²+d+2)δ. Here
T is the interval length, M the number of residue classes and N the
total number of (Q,r) pairs. C is a common upper-bound constant. -/
theorem residue_class_saving {T M N R L B Y C a : ℝ}
    (hN : 0 ≤ N) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hB : 1 ≤ B) (hY : 0 ≤ Y) (hC : 1 ≤ C) (ha : 0 ≤ a) (ha' : a ≤ 1 / 4)
    (ht : T ≤ C * B) (hm : M ≤ C * Y / B ^ (1 / 2 : ℝ))
    (hn : N ≤ C * Y) (hr : R ≤ C) (hl : L ≤ C * B ^ (1 - 4*a)) :
    T * Real.sqrt (M * R * N) + N * Real.sqrt (T * L) ≤ 2 * C^3 * B * Y / B^a := by
  have hb := zero_lt_one.trans_le hB
  have hc := zero_lt_one.trans_le hC
  have hpow : (B ^ a) ^ 2 = B ^ (2*a) := by
    rw [← Real.rpow_mul_natCast hb.le]
    congr 1
    push_cast
    ring
  have hm' : M ≤ C * Y / B ^ (2*a) :=
    hm.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hB (by linarith)))
  have hl' : L ≤ C * (B / B ^ (2*a)) := by
    apply hl.trans
    apply mul_le_mul_of_nonneg_left _ hc.le
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hB (show 1 - 4*a ≤ 1 - 2*a by linarith)) ?_
    rw [Real.rpow_sub hb, Real.rpow_one]
  have hr' : R ≤ C ^ 2 := hr.trans (le_self_pow₀ hC (by decide))
  have hdiag : Real.sqrt (M * R * N) ≤ C^2 * Y / B ^ a := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ C * Y / B ^ (2*a) * C^2 * (C * Y) := by gcongr
      _ = _ := by rw [div_pow, hpow]; ring
  have hoff : Real.sqrt (T * L) ≤ C * B / B ^ a := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ C * B * (C * (B / B ^ (2*a))) := by gcongr
      _ = _ := by rw [div_pow, hpow]; ring
  calc
    _ ≤ C * B * (C^2 * Y / B ^ a) + C * Y * (C * B / B ^ a) := by gcongr
    _ ≤ C * B * (C^2 * Y / B ^ a) + C * Y * (C^2 * B / B ^ a) := by
      gcongr
      exact le_self_pow₀ hC (by decide)
    _ = _ := by ring

/-- Final summation in Lemma 2.2. The set s indexes the selected (u,j),
v i bounds the sum over classes for that pair, and the last term in
hsep is the contribution of the excluded terms in Lemma 3.2. -/
theorem fourier_from_classes {κ : Type*} (s : Finset κ) (v : κ → ℝ) (S : ℂ)
    {d : ℕ} {B Y C a : ℝ} (hB : 1 ≤ B) (hY : 0 ≤ Y) (hC : 0 ≤ C) (ha : a ≤ 1 / 4)
    (hsep : ‖S‖ ≤ (∑ i ∈ s, v i) + C * B ^ ((d : ℝ) - 0.48) * Y)
    (hnum : (s.card : ℝ) ≤ C * B ^ ((d : ℝ) - 1))
    (hv : ∀ i ∈ s, v i ≤ 2 * C^3 * B * Y / B^a) :
    ‖S‖ ≤ (2 * C^4 + C) * (B^d * Y / B^a) := by
  have hb := zero_lt_one.trans_le hB
  have hmain : (∑ i ∈ s, v i) ≤ 2 * C^4 * (B^d * Y / B^a) := by
    calc
      _ ≤ s.card • (2 * C^3 * B * Y / B^a) := sum_le_card_nsmul _ _ _ hv
      _ ≤ C * B ^ ((d : ℝ) - 1) * (2 * C^3 * B * Y / B^a) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = _ := by
        rw [Real.rpow_sub hb, Real.rpow_natCast, Real.rpow_one]
        field_simp
  have herr : C * B ^ ((d : ℝ) - 0.48) * Y ≤ C * (B^d * Y / B^a) := by
    calc
      _ ≤ C * B ^ ((d : ℝ) - a) * Y := by gcongr <;> linarith
      _ = _ := by rw [Real.rpow_sub hb, Real.rpow_natCast]; ring
  rw [add_mul]
  exact hsep.trans (add_le_add hmain herr)

end PrimeFactors
end
