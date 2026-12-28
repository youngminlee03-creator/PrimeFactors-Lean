import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One differencing step in Lemma 3.4

All sums are finite, including for empty integer intervals. We use the
H translates indexed by 0, ..., H-1. The differences of their indices
give the same lags as 1, ..., H.
-/

noncomputable section
namespace PrimeFactors
open Finset
open scoped ComplexConjugate

/-- Overlap correlation after translating by v. -/
def overlap (J : Finset ℤ) (V : ℤ → ℂ) (v : ℤ) : ℂ :=
  ∑ t ∈ J.filter (fun t => t + v ∈ J), V (t + v) * conj (V t)

/-- Cauchy–Schwarz with a multiplier of norm at most one. -/
lemma bounded_cauchy (S : Finset ℤ) (U W : ℤ → ℂ) (hu : ∀ t, ‖U t‖ ≤ 1) :
    ‖∑ t ∈ S, U t * W t‖ ^ 2 ≤ (S.card : ℝ) * ∑ t ∈ S, ‖W t‖ ^ 2 := by
  have h : ‖∑ t ∈ S, U t * W t‖ ≤ ∑ t ∈ S, ‖W t‖ := by
    apply norm_sum_le_of_le
    intro t _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu t)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun t => ‖W t‖)

/-- Expand the square before applying the triangle inequality to the
correlations. This keeps cancellation in the sum over t. -/
lemma square_expansion (S : Finset ℤ) (H : ℕ) (W : ℤ → ℕ → ℂ) :
    ∑ t ∈ S, ‖∑ b ∈ range H, W t b‖ ^ 2 ≤
      ∑ b ∈ range H, ∑ c ∈ range H, ‖∑ t ∈ S, W t b * conj (W t c)‖ := by
  have h (t : ℤ) : ‖∑ b ∈ range H, W t b‖ ^ 2 =
      ∑ b ∈ range H, ∑ c ∈ range H, (W t b * conj (W t c)).re := by
    have hr (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rw [hr, map_sum, sum_mul_sum]
    simp only [Complex.re_sum]
  simp_rw [h]
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun c _ => ?_
  rw [← Complex.re_sum]
  exact Complex.re_le_norm _

/-- A common summation interval containing all the shifted copies. -/
def extended (L R : ℤ) (q H : ℕ) : Finset ℤ := Icc (L - (H : ℤ) * q) R

lemma extended_card (L R : ℤ) (q H : ℕ) :
    ((extended L R q H).card : ℝ) ≤ ((Icc L R).card : ℝ) + (H : ℝ) * q := by
  suffices (extended L R q H).card ≤ (Icc L R).card + H * q by exact_mod_cast this
  rw [extended, Int.card_Icc, Int.card_Icc, ← Nat.cast_mul]
  omega

/-- Shift the zero extension of V from J by bq. -/
def shifted (J : Finset ℤ) (V : ℤ → ℂ) (q : ℕ) (t : ℤ) (b : ℕ) : ℂ :=
  if t + (b : ℤ) * q ∈ J then V (t + (b : ℤ) * q) else 0

private lemma reindex_shift {L R : ℤ} {q H b : ℕ} (hb : b ≤ H) (f V : ℤ → ℂ) :
    (∑ t ∈ extended L R q H, f t * shifted (Icc L R) V q t b) =
      ∑ s ∈ Icc L R, f (s - (b : ℤ) * q) * V s := by
  have hmul : (b : ℤ) * q ≤ (H : ℤ) * q :=
    mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hb) (Int.natCast_nonneg _)
  have hbq : 0 ≤ (b : ℤ) * q := by positivity
  simp only [shifted, mul_ite, mul_zero]
  rw [← sum_filter]
  refine sum_bij' (fun t _ => t + (b : ℤ) * q) (fun s _ => s - (b : ℤ) * q)
    (fun t ht => (mem_filter.mp ht).2) ?_ (fun t _ => add_sub_cancel_right _ _)
    (fun s _ => sub_add_cancel _ _) ?_
  · intro s hs
    refine mem_filter.mpr ⟨mem_Icc.mpr ?_, by simpa using hs⟩
    obtain ⟨hl, hr⟩ := mem_Icc.mp hs
    change L - (H : ℤ) * q ≤ s - (b : ℤ) * q ∧ s - (b : ℤ) * q ≤ R
    omega
  · intro t _
    simp

lemma periodic_average {L R : ℤ} {q H : ℕ} {U : ℤ → ℂ} (V : ℤ → ℂ)
    (hper : Function.Periodic U (q : ℤ)) :
    (H : ℂ) * (∑ t ∈ Icc L R, U t * V t) =
      ∑ t ∈ extended L R q H, U t * ∑ b ∈ range H, shifted (Icc L R) V q t b := by
  simp_rw [mul_sum (range H)]
  rw [sum_comm]
  have h (b : ℕ) (hb : b ∈ range H) :
      (∑ t ∈ extended L R q H, U t * shifted (Icc L R) V q t b) =
        ∑ s ∈ Icc L R, U s * V s := by
    rw [reindex_shift (mem_range.mp hb).le]
    exact sum_congr rfl fun s _ => by rw [(hper.nat_mul b).sub_eq]
  rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul]

/-- Reindex by the smaller shift, retaining exactly the overlap. -/
lemma pair_overlap {L R : ℤ} {q H b c : ℕ} (V : ℤ → ℂ) (hc : c ≤ H) (hcb : c ≤ b) :
    (∑ t ∈ extended L R q H,
      shifted (Icc L R) V q t b * conj (shifted (Icc L R) V q t c)) =
    overlap (Icc L R) V (((b - c : ℕ) : ℤ) * q) := by
  have hconj (t : ℤ) : conj (shifted (Icc L R) V q t c) =
      shifted (Icc L R) (fun s => conj (V s)) q t c := by
    unfold shifted
    split <;> simp
  simp_rw [hconj]
  rw [reindex_shift hc (fun t => shifted (Icc L R) V q t b), overlap, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  have heq : s - (c : ℤ) * q + (b : ℤ) * q = s + ((b - c : ℕ) : ℤ) * q := by
    rw [Nat.cast_sub hcb]
    ring
  rw [shifted, heq, ite_mul, zero_mul]

lemma diagonal_bound (J : Finset ℤ) {V : ℤ → ℂ} (hv : ∀ t, ‖V t‖ ≤ 1) :
    ‖overlap J V 0‖ ≤ (J.card : ℝ) := by
  simp only [overlap, add_zero, filter_mem_eq_inter, inter_self]
  calc
    _ ≤ ∑ _t ∈ J, (1 : ℝ) := by
      apply norm_sum_le_of_le
      intro t _
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hv t)).trans (hv t)
    _ = _ := by simp

lemma reverse_norm (S : Finset ℤ) (W : ℤ → ℕ → ℂ) (b c : ℕ) :
    ‖∑ t ∈ S, W t b * conj (W t c)‖ = ‖∑ t ∈ S, W t c * conj (W t b)‖ := by
  rw [← Complex.norm_conj, map_sum]
  simp [mul_comm]

private lemma pair_bound {L R : ℤ} {q H b c : ℕ} {V : ℤ → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ t, ‖V t‖ ≤ 1)
    (hcorr : ∀ a : ℕ, 1 ≤ a → a ≤ H → ‖overlap (Icc L R) V ((a : ℤ) * q)‖ ≤ C)
    (hb : b < H) (hc : c < H) :
    ‖∑ t ∈ extended L R q H, shifted (Icc L R) V q t b * conj (shifted (Icc L R) V q t c)‖ ≤
      (if b = c then ((Icc L R).card : ℝ) else 0) + C := by
  rcases lt_trichotomy b c with h | h | h
  · rw [if_neg h.ne, zero_add, reverse_norm, pair_overlap V hb.le h.le]
    exact hcorr (c - b) (by omega) (by omega)
  · subst b
    rw [if_pos rfl, pair_overlap V hc.le le_rfl, Nat.sub_self, Nat.cast_zero, zero_mul]
    exact (diagonal_bound _ hv).trans (le_add_of_nonneg_right hC)
  · rw [if_neg h.ne', zero_add, pair_overlap V hc.le h.le]
    exact hcorr (b - c) (by omega) (by omega)

/-- There are exactly H diagonal terms. The off-diagonal terms are
bounded by H² times a uniform overlap bound. -/
private lemma sum_pair_bounds (H : ℕ) (N C : ℝ) :
    (∑ b ∈ range H, ∑ c ∈ range H, ((if b = c then N else 0) + C)) =
      H * N + (H : ℝ) ^ 2 * C := by
  have hrow (b : ℕ) (hb : b ∈ range H) :
      (∑ c ∈ range H, ((if b = c then N else 0) + C)) = N + H * C := by
    rw [sum_add_distrib, sum_ite_eq, if_pos hb, sum_const, card_range, nsmul_eq_mul]
  rw [sum_congr rfl hrow, sum_const, card_range, nsmul_eq_mul]
  ring

/-- Finite van der Corput differencing with a periodic factor. Here
C bounds all the positive-lag correlations of V on their actual overlaps.
The bound also holds for H = 0 and q = 0. -/
theorem van_der_corput_step {L R : ℤ} {q H : ℕ} {U V : ℤ → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hu : ∀ t, ‖U t‖ ≤ 1) (hv : ∀ t, ‖V t‖ ≤ 1)
    (hper : Function.Periodic U (q : ℤ))
    (hcorr : ∀ a : ℕ, 1 ≤ a → a ≤ H → ‖overlap (Icc L R) V ((a : ℤ) * q)‖ ≤ C) :
    (H : ℝ) ^ 2 * ‖∑ t ∈ Icc L R, U t * V t‖ ^ 2 ≤
      (((Icc L R).card : ℝ) + H * (q : ℝ)) *
      (H * ((Icc L R).card : ℝ) + (H : ℝ) ^ 2 * C) := by
  let J := Icc L R
  let S := extended L R q H
  let W := shifted J V q
  have he : (H : ℝ) ^ 2 * ‖∑ t ∈ J, U t * V t‖ ^ 2 =
      ‖∑ t ∈ S, U t * ∑ b ∈ range H, W t b‖ ^ 2 := by
    unfold S W J
    rw [← periodic_average V hper, norm_mul, Complex.norm_natCast, mul_pow]
  have hsum : ∑ t ∈ S, ‖∑ b ∈ range H, W t b‖ ^ 2 ≤
      H * (J.card : ℝ) + (H : ℝ) ^ 2 * C := by
    refine (square_expansion S H W).trans ?_
    rw [← sum_pair_bounds]
    exact sum_le_sum fun b hb => sum_le_sum fun c hc =>
      pair_bound hC hv hcorr (mem_range.mp hb) (mem_range.mp hc)
  rw [he]
  refine (bounded_cauchy S U (fun t => ∑ b ∈ range H, W t b) hu).trans ?_
  exact mul_le_mul (extended_card L R q H) hsum
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- Normalized form of the differencing inequality in Lemma 3.4.
For intervals contained in [-2B,2B] with B ≥ 1 one may take |J| ≤ 5B.
T bounds the magnitudes of the overlap sums divided by B. -/
theorem differencing {L R : ℤ} {q H : ℕ} {U V : ℤ → ℂ} {B T : ℝ}
    (hB : 0 < B) (hH : 1 ≤ H) (hJ : ((Icc L R).card : ℝ) ≤ 5 * B)
    (hshift : (H : ℝ) * q ≤ B) (hT : 0 ≤ T)
    (hu : ∀ t, ‖U t‖ ≤ 1) (hv : ∀ t, ‖V t‖ ≤ 1)
    (hper : Function.Periodic U (q : ℤ))
    (hcorr : ∀ a : ℕ, 1 ≤ a → a ≤ H → ‖overlap (Icc L R) V ((a : ℤ) * q)‖ / B ≤ T) :
    (‖∑ t ∈ Icc L R, U t * V t‖ / B) ^ 2 ≤ 30 * (1 / (H : ℝ) + T) := by
  have hH' : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have h := van_der_corput_step (mul_nonneg hT hB.le) hu hv hper
    (fun a ha ha' => (div_le_iff₀ hB).mp (hcorr a ha ha'))
  have hs : ((Icc L R).card : ℝ) + H * (q : ℝ) ≤ 6 * B := by linarith
  have hb := h.trans (mul_le_mul hs
    (add_le_add (mul_le_mul_of_nonneg_left hJ hH'.le) le_rfl) (by positivity) (by positivity))
  calc
    _ = ((H : ℝ) ^ 2 * ‖∑ t ∈ Icc L R, U t * V t‖ ^ 2) / ((H : ℝ) ^ 2 * B ^ 2) := by
      rw [mul_div_mul_left _ _ (pow_pos hH' 2).ne', div_pow]
    _ ≤ 6 * B * (H * (5 * B) + (H : ℝ) ^ 2 * (T * B)) / ((H : ℝ) ^ 2 * B ^ 2) :=
      div_le_div_of_nonneg_right hb (by positivity)
    _ = 30 * (1 / (H : ℝ)) + 6 * T := by field_simp; ring
    _ ≤ _ := by linarith

end PrimeFactors
end
