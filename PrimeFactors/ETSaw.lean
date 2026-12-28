import PrimeFactors.ETBase

/-!
# Discrete Fourier coefficients of translated sawtooth functions

A cyclic shift puts the samples of one sawtooth in decreasing order and
gives its constant term. For the other coefficients the total variation
over a cycle is at most two, and translations by grid points factor out.
-/

noncomputable section
namespace PrimeFactors.ET
open Finset Real
open scoped ComplexConjugate

variable {h L : ℕ}

private theorem cyclic_sum {α : Type*} [AddCommGroup α] {f : ℕ → α}
    (hper : ∀ j, f (j + L) = f j) (r : ℕ) :
    ∑ j ∈ range L, f (j + r) = ∑ j ∈ range L, f j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← ih]
    have he := sum_range_succ' (fun j => f (j + r)) L
    rw [sum_range_succ, add_comm L r, hper, zero_add] at he
    simpa only [add_right_comm _ 1 r, add_assoc] using (add_right_cancel he).symm

private def tooth (L : ℕ) (t : ℝ) (j : ℕ) := Int.fract (t - grid L j) - 1/2

private theorem grid_add (L j r : ℕ) : grid L (j + r) = grid L j + grid L r := by
  simp only [grid, Nat.cast_add, add_div]

private theorem grid_full (hL : 0 < L) : grid L L = 1 :=
  div_self (Nat.cast_ne_zero.mpr hL.ne')

private theorem tooth_periodic (hL : 0 < L) (t : ℝ) (j : ℕ) :
    tooth L t (j + L) = tooth L t j := by
  rw [tooth, grid_add, grid_full hL, ← sub_sub, Int.fract_sub_one]
  rfl

private theorem tooth_dc (hL : 0 < L) (t : ℝ) :
    |∑ j ∈ range L, tooth L t j| ≤ 1 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  let r := ⌊Int.fract t * L⌋₊
  have hr₁ : (r : ℝ) ≤ Int.fract t * L :=
    Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hL'.le)
  have hr₂ : Int.fract t * L < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have he (j : ℕ) (hj : j ∈ range L) :
      tooth L t (j+(r+1)) = Int.fract t + 1/2 - ((r : ℝ) + 1 + j) / L := by
    have hj' : (j : ℝ) + 1 ≤ L := by exact_mod_cast (mem_range.mp hj)
    unfold tooth
    have hf : Int.fract (t - grid L (j+(r+1))) =
        Int.fract t + 1 - ((r : ℝ) + 1 + j) / L := by
      apply Int.fract_eq_iff.mpr
      refine ⟨?_,?_,⌊t⌋ - 1,?_⟩
      · rw [sub_nonneg, div_le_iff₀ hL']
        linarith
      · rw [sub_lt_comm, lt_div_iff₀ hL']
        linarith [Nat.cast_nonneg (α := ℝ) j]
      · unfold grid Int.fract
        push_cast
        ring
    rw [hf]
    ring
  have hsum : ∑ j ∈ range L, tooth L t j = Int.fract t * L - r - 1/2 := by
    have hj := congrArg (fun n : ℕ => (n : ℝ)) (sum_range_id_mul_two L)
    push_cast [Nat.cast_sub (show 1 ≤ L from hL)] at hj
    have hdiv (f : ℕ → ℝ) : ∑ j ∈ range L, f j / (L : ℝ) = (∑ j ∈ range L, f j) / L := by
      simp only [div_eq_mul_inv, sum_mul]
    rw [← cyclic_sum (tooth_periodic hL t) (r+1), sum_congr rfl he, sum_sub_distrib,
      sum_const, card_range, nsmul_eq_mul, hdiv, sum_add_distrib,
      sum_const, card_range, nsmul_eq_mul]
    field_simp
    linarith only [hj]
  rw [hsum, abs_le]
  constructor <;> linarith

theorem saw_dc {ι : Type*} {s : Finset ι} {z : ι → ℝ} (hL : 0 < L) (t : ℝ) :
    |∑ j ∈ Finset.range L, saw s z (t-grid L j)| ≤ (s.card : ℝ) := by
  unfold saw
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ s, (1 : ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      simpa only [tooth, sub_right_comm (t) (z i)] using tooth_dc hL (t-z i)
    _ = _ := by simp

private def tone (h L j : ℕ) := phase ((h : ℝ) * grid L j)
private def spectrum (h L : ℕ) (t : ℝ) :=
  ∑ j ∈ range L, (tooth L t j : ℂ) * tone h L j

private theorem tone_add (h L j r : ℕ) :
    tone h L (j+r) = tone h L j * tone h L r := by
  rw [tone, grid_add, mul_add, ph_add]
  rfl

private theorem tone_periodic (hL : 0 < L) (h j : ℕ) :
    tone h L (j+L) = tone h L j := by
  have he : tone h L L = 1 := by
    rw [tone, grid_full hL, mul_one]
    simpa only [Int.cast_natCast] using ph_int (h : ℤ)
  rw [tone_add, he, mul_one]

private theorem spectrum_cyclic (hL : 0 < L) (h r : ℕ) (t : ℝ) :
    ∑ j ∈ range L, (tooth L t (j+r) : ℂ) * tone h L (j+r) = spectrum h L t :=
  cyclic_sum (f := fun j => (tooth L t j : ℂ) * tone h L j)
    (fun j => by simp only [tooth_periodic hL, tone_periodic hL]) r

private theorem tooth_variation (hL : 0 < L) (t : ℝ) :
    (∑ j ∈ range L, |tooth L t j - tooth L t (j+1)|) ≤ 2 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hstep (j : ℕ) : tooth L t j - tooth L t (j+1) ≤ 1/(L : ℝ) := by
    have he : grid L (j+1) = grid L j + 1/(L : ℝ) := by rw [grid_add]; simp [grid]
    have hf : (⌊t - grid L (j+1)⌋ : ℝ) ≤ ⌊t - grid L j⌋ := by
      apply Int.cast_le.mpr
      apply Int.floor_mono
      rw [he]
      linarith [one_div_pos.mpr hL']
    unfold tooth Int.fract
    rw [he] at hf ⊢
    linarith
  calc
    _ ≤ ∑ j ∈ range L, (2 / (L : ℝ) + (tooth L t (j+1) - tooth L t j)) := by
      refine sum_le_sum fun j _ => abs_le.mpr ⟨?_,?_⟩
      · linarith [show 0 < (2 : ℝ) / L by positivity]
      · rw [show (2 : ℝ) / L = 2 * (1 / (L : ℝ)) by ring]
        linarith [hstep j]
    _ = 2 := by
      have hp : tooth L t L = tooth L t 0 := by simpa using tooth_periodic hL t 0
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_range_sub, hp, sub_self,
        add_zero, mul_div_cancel₀ _ hL'.ne']

private theorem spectrum_bound (hh : 1 ≤ h) (hL : 0 < L) (t : ℝ)
    (hph : 4 * ((h:ℝ)/L) ≤ ‖phase ((h:ℝ)/L) - 1‖) :
    ‖spectrum h L t‖ ≤ (L : ℝ) / h := by
  have hh' : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hd : spectrum h L t * (phase ((h : ℝ) / L) - 1) =
      ∑ j ∈ range L, ((tooth L t j : ℂ) - (tooth L t (j+1) : ℂ)) * tone h L (j+1) := by
    have ht : phase ((h : ℝ) / L) = tone h L 1 := by simp [tone, grid, div_eq_mul_inv]
    rw [ht, mul_sub, mul_one]
    conv_lhs => rhs; rw [← spectrum_cyclic hL h 1 t]
    unfold spectrum
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [sub_mul, mul_assoc, tone_add]
  apply le_of_mul_le_mul_right _ (show 0 < 4 * ((h : ℝ) / L) by positivity)
  calc
    _ ≤ ‖spectrum h L t * (phase ((h : ℝ) / L) - 1)‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hph (norm_nonneg _)
    _ ≤ ∑ j ∈ range L, |tooth L t j - tooth L t (j+1)| := by
      rw [hd]
      refine norm_sum_le_of_le _ (fun j _ => ?_)
      rw [norm_mul, tone, ph_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    _ ≤ 2 := tooth_variation hL t
    _ ≤ _ := by field_simp; norm_num

private theorem shifted_spectrum (hL : 0 < L) (h r : ℕ) (t : ℝ) :
    (∑ j ∈ range L, ((Int.fract (t - grid L j - grid L r) - 1/2 : ℝ) : ℂ) *
      phase ((h : ℝ) * grid L j)) = spectrum h L t * conj (tone h L r) := by
  rw [← spectrum_cyclic hL h r t, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hn : ‖tone h L r‖ = 1 := ph_norm _
  rw [tooth, grid_add, ← sub_sub, tone_add, mul_assoc, mul_assoc,
    Complex.mul_conj', hn, Complex.ofReal_one, one_pow, mul_one]
  rfl

theorem saw_coeff {ι : Type*} {s : Finset ι} {z : ι → ℝ} {h L : ℕ}
    (hh : 1 ≤ h) (hL : 2*h ≤ L) (hz : ∀ i ∈ s, ∃ r : ℕ, z i = grid L r) (t : ℝ)
    (hph : 4 * ((h:ℝ)/L) ≤ ‖phase ((h:ℝ)/L) - 1‖) :
    ‖∑ j ∈ Finset.range L, (saw s z (t-grid L j) : ℂ) * phase ((h:ℝ) * grid L j)‖ ≤
      ((L:ℝ) / h) * ‖∑ i ∈ s, phase ((h:ℝ) * z i)‖ := by
  have hL' : 0 < L := by omega
  have he : (∑ j ∈ range L, (saw s z (t-grid L j) : ℂ) * phase ((h:ℝ) * grid L j)) =
      spectrum h L t * conj (∑ i ∈ s, phase ((h:ℝ) * z i)) := by
    simp only [saw, Complex.ofReal_sum, sum_mul]
    rw [sum_comm, map_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨r,hr⟩ := hz i hi
    rw [hr]
    exact shifted_spectrum hL' h r t
  rw [he, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right (spectrum_bound hh hL' t hph) (norm_nonneg _)

end PrimeFactors.ET
