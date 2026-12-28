import PrimeFactors.ETExpansion
import PrimeFactors.ETKernel
import PrimeFactors.ETSaw
import PrimeFactors.ETUnsmooth
import PrimeFactors.Boxes

/-!
# Erdős–Turán for rational samples on the circle

The common grid can be arbitrarily fine. Its size disappears from
the discrepancy bound. The application uses the actual denominators pQ.
-/
noncomputable section
namespace PrimeFactors
open Finset Real ET

variable {ι : Type*} {s : Finset ι} {z : ι → ℝ} {H L : ℕ}

def weightedFourier (s : Finset ι) (z : ι → ℝ) (H : ℕ) :=
  ∑ h ∈ range H, (1/(h : ℝ)) * ‖∑ i ∈ s, phase ((h:ℝ)*z i)‖

theorem erdos_turan (hH : 1 ≤ H) (hL : 2*H ≤ L)
    (hz : ∀ i ∈ s, 0 ≤ z i ∧ z i < 1)
    (hgrid : ∀ i ∈ s, ∃ r : ℕ, z i = grid L r) :
    FixedIntervals s z (132 * (s.card:ℝ) / H + 8 * weightedFourier s z H) := by
  let u := fun h : ℕ => 1/(h : ℝ) * ‖∑ i ∈ s, phase ((h:ℝ) * z i)‖
  let D := (s.card:ℝ)/H + 2 * weightedFourier s z H
  have hD : 0 ≤ D := by
    unfold D weightedFourier
    positivity
  have hLp : 0 < L := by omega
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr hLp
  have hHp : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have hb (t : ℝ) : |smooth s z H L t| ≤ (H:ℝ) * L * D := by
    let v := fun j => saw s z (t - grid L j)
    have hcoef (h : ℕ) (hh : 1 ≤ h) (hh' : h < H) :
        ‖∑ j ∈ range L, (v j : ℂ) * phase (h * grid L j)‖ ≤ L * u h := by
      have hhl : 2 * h ≤ L := by omega
      have hb : (h:ℝ)/L ≤ 1/2 := by
        rw [div_le_div_iff₀ hl (by norm_num : (0:ℝ)<2), one_mul, mul_comm]
        exact_mod_cast hhl
      refine (saw_coeff hh hhl hgrid t (phase_lower (by positivity) hb)).trans_eq ?_
      unfold u
      ring
    refine (expansion_bound (H := H) (v := v) (u := fun h => (L:ℝ) * u h)
      (fun h => by unfold u; positivity) (by simp [u]) (saw_dc hLp t) hcoef).trans ?_
    rw [← mul_sum]
    change (H:ℝ) * s.card + 2 * H * (L * weightedFourier s z H) ≤ _
    unfold D
    rw [mul_add, ← mul_assoc, mul_right_comm (H:ℝ) (L:ℝ) ((s.card:ℝ)/H),
      mul_div_cancel₀ _ hHp.ne']
    nlinarith [mul_le_mul_of_nonneg_right
      (show (H : ℝ) ≤ L by exact_mod_cast (show H ≤ L by omega)) (Nat.cast_nonneg (α := ℝ) s.card)]
  have h := unsmooth hH hL hz hD (mass hH hL) (tail hH hL) hb
  convert h using 1
  unfold D
  ring


theorem erdos_turan_uniform {E : ℝ} (hH : 1 ≤ H) (hL : 2*H ≤ L)
    (hz : ∀ i ∈ s, 0 ≤ z i ∧ z i < 1)
    (hgrid : ∀ i ∈ s, ∃ r : ℕ, z i = grid L r) (he : 0 ≤ E)
    (hf : FourierBound s z H E) :
    FixedIntervals s z (132 * (s.card:ℝ) / H + 8 * ((1+log H) * E)) := by
  have hw : weightedFourier s z H ≤ (1+log H)*E := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (harmonic_bound hH) he)
    rw [sum_mul]
    refine sum_le_sum fun h hh => ?_
    by_cases h0 : h = 0
    · simp [h0]
    exact mul_le_mul_of_nonneg_left (hf _ (by omega) (mem_range.mp hh).le) (by positivity)
  intro a b ha hab hb
  exact (erdos_turan hH hL hz hgrid a b ha hab hb).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (by norm_num)))

theorem sample_grid {s : Finset Sample} {F : Polynomial ℤ} {d : ℕ} {X : ℝ}
    (hs : s ⊆ samples F d X) (H : ℕ) :
    ∃ L : ℕ, 2*H ≤ L ∧ ∀ i ∈ s, ∃ r : ℕ, location i = grid L r := by
  let D := ∏ i ∈ s, modulus i.1
  have hd : 0 < D := prod_pos fun i hi => modulus_pos (mem_sample_tuple (hs hi))
  refine ⟨(2*H+1)*D, le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hd), ?_⟩
  intro i hi
  have hdiv : modulus i.1 ∣ (2*H+1)*D :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem (fun x : Sample => modulus x.1) hi) _
  obtain ⟨k,hk⟩ := hdiv
  have hk' : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ Nat.mul_pos (Nat.succ_pos (2*H)) hd)
  refine ⟨i.2*k,?_⟩
  rw [location, mCoord, grid, hk, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hk'.ne')]

end PrimeFactors
