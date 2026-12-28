import PrimeFactors.ETBase

/-!
# Removing the smoothing in the Erdős–Turán bound

The sawtooth rises with slope one between downward jumps. Two shifted
kernel averages therefore give upper and lower bounds. The far part of
the kernel has at most one quarter of its mass, so its contribution can
be absorbed into the supremum of the absolute value of the sawtooth sum.
-/

noncomputable section
namespace PrimeFactors.ET
open Finset Real

variable {ι : Type*} {s : Finset ι} {z : ι → ℝ}

private theorem saw_rise {a b u : ℝ} (hab : a ≤ b) (hu : b - a ≤ u) :
    saw s z b - saw s z a ≤ (s.card : ℝ) * u := by
  rw [saw, saw, ← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  have h := Int.cast_le (R := ℝ) |>.mpr
    (Int.floor_mono (sub_le_sub_right hab (z i)))
  unfold Int.fract
  linarith

private theorem saw_period (t : ℝ) : saw s z (t+1) = saw s z t := by
  unfold saw
  refine sum_congr rfl fun i _ => ?_
  rw [show t + 1 - z i = (t - z i) + 1 by ring, Int.fract_add_one]

private theorem saw_bounded (s : Finset ι) (z : ι → ℝ) :
    ∃ W : ℝ, 0 ≤ W ∧ (∀ t, |saw s z t| ≤ W) ∧
      ∀ W' : ℝ, (∀ t, |saw s z t| ≤ W') → W ≤ W' := by
  let T := Set.range fun t => |saw s z t|
  have hb : BddAbove T := by
    refine ⟨(s.card : ℝ), ?_⟩
    rintro _ ⟨t,rfl⟩
    change |saw s z t| ≤ _
    rw [saw, ← mul_one (s.card : ℝ), ← nsmul_eq_mul, ← sum_const]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    exact abs_le.mpr (by constructor <;>
      linarith [Int.fract_nonneg (t-z i), Int.fract_lt_one (t-z i)])
  have h (t : ℝ) : |saw s z t| ≤ sSup T := le_csSup hb (Set.mem_range_self t)
  refine ⟨sSup T, (abs_nonneg _).trans (h 0), h, ?_⟩
  intro W' hw
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t,rfl⟩
  exact hw t

private theorem saw_near {H L j : ℕ} (hH : 1 ≤ H) (hL : 2 * H ≤ L)
    (hj : j ∈ range L) (hn : j ∉ far H L) (t : ℝ) :
    saw s z t - saw s z (t - 16 / H - grid L j) ≤ (s.card : ℝ) * (32 / H) ∧
    saw s z (t + 16 / H - grid L j) - saw s z t ≤ (s.card : ℝ) * (32 / H) := by
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hg : 0 ≤ grid L j := by unfold grid; positivity
  have hg' : grid L j < 1 := (div_lt_one hl).mpr (Nat.cast_lt.mpr (mem_range.mp hj))
  have hn' : grid L j < 16 / H ∨ 1 - 16 / H < grid L j := by
    by_contra! he
    exact hn (mem_filter.mpr ⟨hj, he⟩)
  have he : 32 / (H : ℝ) = 2 * (16 / H) := by ring
  have hpos : 0 < 16 / (H : ℝ) := by positivity
  rcases hn' with h | h
  · exact ⟨saw_rise (by linarith) (by linarith), saw_rise (by linarith) (by linarith)⟩
  · rw [← saw_period (s := s) (z := z) (t - 16 / H - grid L j),
      ← saw_period (s := s) (z := z) (t + 16 / H - grid L j)]
    exact ⟨saw_rise (by linarith) (by linarith), saw_rise (by linarith) (by linarith)⟩

private theorem weighted_error {H L : ℕ} {W A : ℝ} (hW : 0 ≤ W) (hA : 0 ≤ A)
    (hm : ∑ j ∈ range L, kernel H L j = (H : ℝ) * L)
    (ht : ∑ j ∈ far H L, kernel H L j ≤ (H : ℝ) * L / 4)
    (f : ℕ → ℝ) (h : ∀ j ∈ range L, j ∉ far H L → f j ≤ A)
    (h' : ∀ j ∈ range L, f j ≤ 2 * W) :
    (∑ j ∈ range L, kernel H L j * f j) ≤ (H : ℝ) * L * (A + W / 2) := by
  let P (j : ℕ) := 16 / (H : ℝ) ≤ grid L j ∧ grid L j ≤ 1 - 16 / (H : ℝ)
  have he : (∑ j ∈ range L, if P j then kernel H L j else 0) ≤ (H : ℝ) * L / 4 := by
    rw [← sum_filter]
    exact ht
  calc
    _ ≤ ∑ j ∈ range L,
        (kernel H L j * A + (if P j then kernel H L j else 0) * (2 * W)) := by
      refine sum_le_sum fun j hj => ?_
      have hk : 0 ≤ kernel H L j := sq_nonneg _
      by_cases hp : P j
      · rw [if_pos hp]
        exact le_add_of_nonneg_of_le (mul_nonneg hk hA)
          (mul_le_mul_of_nonneg_left (h' j hj) hk)
      · rw [if_neg hp, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left (h j hj (fun he => hp (mem_filter.mp he).2)) hk
    _ ≤ (H : ℝ) * L * A + (H : ℝ) * L / 4 * (2 * W) := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, hm]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he (by positivity))
    _ = _ := by ring

private theorem saw_estimate {H L : ℕ} {D : ℝ} (hH : 1 ≤ H) (hL : 2 * H ≤ L)
    (hm : ∑ j ∈ range L, kernel H L j = (H : ℝ) * L)
    (ht : ∑ j ∈ far H L, kernel H L j ≤ (H : ℝ) * L / 4)
    (hb : ∀ t : ℝ, |smooth s z H L t| ≤ (H : ℝ) * L * D) (t : ℝ) :
    |saw s z t| ≤ 2 * D + 64 * (s.card : ℝ) / H := by
  obtain ⟨W,hW,hw,hleast⟩ := saw_bounded s z
  let A := (s.card : ℝ) * (32 / H)
  have hA : 0 ≤ A := by unfold A; positivity
  have hM : 0 < (H : ℝ) * L :=
    mul_pos (Nat.cast_pos.mpr hH) (Nat.cast_pos.mpr (by omega))
  have hdiff (a b : ℝ) : saw s z a - saw s z b ≤ 2 * W := by
    linarith only [(abs_le.mp (hw a)).2, (abs_le.mp (hw b)).1]
  have hbound : W ≤ D + A + W / 2 := by
    refine hleast _ fun u => abs_le.mpr ?_
    have hnear := fun j hj hn => saw_near (s := s) (z := z) hH hL (j := j) hj hn u
    have h₁ := weighted_error hW hA hm ht
      (fun j => saw s z u - saw s z (u - 16 / H - grid L j))
      (fun j hj hn => (hnear j hj hn).1) (fun _ _ => hdiff _ _)
    have h₂ := weighted_error hW hA hm ht
      (fun j => saw s z (u + 16 / H - grid L j) - saw s z u)
      (fun j hj hn => (hnear j hj hn).2) (fun _ _ => hdiff _ _)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hm] at h₁ h₂
    have h₃ := (abs_le.mp (hb (u - 16 / H))).2
    have h₄ := (abs_le.mp (hb (u + 16 / H))).1
    unfold smooth at h₃ h₄
    constructor
    · apply le_of_mul_le_mul_left _ hM
      linarith only [h₂, h₄]
    · apply le_of_mul_le_mul_left _ hM
      linarith only [h₁, h₃]
  refine (hw t).trans ?_
  refine le_trans (show W ≤ 2 * D + 2 * A by linarith only [hbound]) ?_
  unfold A
  exact le_of_eq (by ring)

/-- A fractional part at its jump takes the value zero. This gives the
right-closed interval convention, including samples equal to an endpoint. -/
private theorem fract_term {a x : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hx : 0 ≤ x) (hx' : x < 1) :
    Int.fract (a-x) = a-x + if a < x then 1 else 0 := by
  by_cases h : a < x
  · rw [if_pos h, ← Int.fract_add_one]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  · rw [if_neg h, add_zero]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

private theorem saw_interval (hz : ∀ i ∈ s, 0 ≤ z i ∧ z i < 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    (((s.filter fun i => a < z i ∧ z i ≤ b).card : ℝ)) - s.card * (b-a) =
      saw s z a - saw s z b := by
  rw [saw, saw, ← sum_sub_distrib, ← sum_boole, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨h₁,h₂⟩ := hz i hi
  rw [fract_term ha (hab.trans_lt hb) h₁ h₂, fract_term (ha.trans hab) hb h₁ h₂]
  split_ifs <;> grind

/-- Unsmoothing the shifted averages costs O(N/H), uniformly for intervals
(a,b] and with the original indexing of repeated sample points. -/
theorem unsmooth {ι : Type*} {s : Finset ι} {z : ι → ℝ} {H L : ℕ} {D : ℝ}
    (hH : 1 ≤ H) (hL : 2*H ≤ L) (hz : ∀ i ∈ s, 0 ≤ z i ∧ z i < 1) (hD : 0 ≤ D)
    (hm : ∑ j ∈ Finset.range L, kernel H L j = (H:ℝ)*L)
    (ht : ∑ j ∈ far H L, kernel H L j ≤ (H:ℝ)*L/4)
    (hb : ∀ t : ℝ, |smooth s z H L t| ≤ (H:ℝ)*L*D) :
    FixedIntervals s z (4*D + 128*(s.card:ℝ)/H) := by
  intro a b ha hab hb'
  rw [saw_interval hz ha hab hb']
  by_cases he : a = b
  · rw [he, sub_self, abs_zero]
    positivity
  refine (abs_sub _ _).trans ?_
  have h := saw_estimate hH hL hm ht hb
  exact (add_le_add (h a) (h b)).trans_eq (by ring)

end PrimeFactors.ET
