import PrimeFactors.LandauClass
import PrimeFactors.LandauCover
import PrimeFactors.LandauLattice

/-!
# Power-saving error in the number of integral ideals

For each ideal class use the lattice discrepancy estimate on the dilated
fundamental region. The exponent is 1 − 1/[K:ℚ]. The known limit for the
number of ideals identifies the leading coefficient after summation.
-/

noncomputable section
namespace PrimeFactors

open NumberField Ideal Finset Filter Topology Real MeasureTheory
open scoped Classical Pointwise nonZeroDivisors

namespace Landau

private theorem scale_estimate {d : ℕ} (hd : 0 < d) {m t C c : ℝ}
    (hm : 1 ≤ m) (ht : 0 < t) (hC : 0 < C) {A : ℝ → ℝ}
    (he : ∀ x r : ℝ, 1 ≤ r → r ^ d = x * m →
      |A x * t - c * r ^ d| ≤ C * r ^ (d-1)) :
    ∃ b D : ℝ, 0 < D ∧ ∀ x : ℝ, 1 ≤ x →
      |A x - b * x| ≤ D * x ^ (1 - (d : ℝ)⁻¹) := by
  have hm' := zero_lt_one.trans_le hm
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨c*m/t, C * m ^ (1 - (d : ℝ)⁻¹) / t, by positivity, fun x hx => ?_⟩
  have hx' := zero_lt_one.trans_le hx
  let r := (x*m) ^ (d : ℝ)⁻¹
  have hr : 1 ≤ r := one_le_rpow (one_le_mul_of_one_le_of_one_le hx hm) (by positivity)
  have hrx : r ^ d = x*m := rpow_inv_natCast_pow (by positivity) hd.ne'
  have hpow : r ^ (d-1) = (x*m) ^ (1 - (d : ℝ)⁻¹) := by
    unfold r
    rw [← rpow_mul_natCast (by positivity), Nat.cast_sub hd, Nat.cast_one,
      mul_sub, inv_mul_cancel₀ hd'.ne', mul_one]
  have h := he x r hr hrx
  rw [hrx, hpow, mul_rpow hx'.le hm'.le] at h
  calc
    _ = |A x * t - c * (x*m)| / t := by
      rw [show A x - c*m/t*x = (A x*t - c*(x*m))/t by field_simp,
        abs_div, abs_of_pos ht]
    _ ≤ _ := (div_le_div_of_nonneg_right h ht.le).trans_eq (by ring)

theorem class_estimate {K : Type} [Field K] [NumberField K] (c : ClassGroup (𝓞 K)) :
    ∃ b D : ℝ, 0 < D ∧ ∀ x : ℝ, 1 ≤ x →
      |classCount c x - b * x| ≤ D * x ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  obtain ⟨J,hJ⟩ := ClassGroup.mk0_surjective c⁻¹
  obtain ⟨C,hC,he⟩ := lattice_bound (classLattice J) (bounded_region K)
    (measurable_region K) (cover_region K)
  have hm : 1 ≤ (absNorm J.val : ℝ) := Nat.one_le_cast.mpr (absNorm_pos_of_nonZeroDivisors J)
  have ht : 0 < (Units.torsionOrder K : ℝ) := Nat.cast_pos.mpr (Units.torsionOrder_pos K)
  refine scale_estimate (c := volume.real (region K) / ZLattice.covolume (classLattice J))
    Module.finrank_pos hm ht hC (fun x r hr hrx => ?_)
  rw [class_count_eq hJ (zero_lt_one.trans_le hr) hrx]
  simpa only [mixedEmbedding.euclidean.finrank] using he r hr

private theorem limit_of_estimate {a b C : ℝ} {f : ℝ → ℝ} (ha : 0 < a)
    (h : ∀ x : ℝ, 1 ≤ x → |f x - b*x| ≤ C*x^(1-a)) :
    Tendsto (fun x => f x / x) atTop (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    ((tendsto_const_nhds (x := C)).div_atTop (tendsto_rpow_atTop ha)).eventually_lt_const hε]
    with x hx hεx
  have hx' := zero_lt_one.trans_le hx
  rw [Real.dist_eq, show f x / x - b = (f x - b*x) / x by field_simp, abs_div, abs_of_pos hx']
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (h x hx) hx'.le) ?_
  rw [rpow_sub hx', rpow_one]
  convert hεx using 1
  field_simp

end Landau

open Landau

theorem idealA_landau (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |idealA K x - dedekindZeta_residue K * x| ≤ C * x ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  choose b D hb using (class_estimate (K := K))
  let B := ∑ c, b c
  let C := ∑ c, D c
  have hC : 0 < C := sum_pos (fun c _ => (hb c).1) univ_nonempty
  have h (x : ℝ) (hx : 1 ≤ x) :
      |idealA K x - B * x| ≤ C * x ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
    unfold B C
    rw [sum_classCount, sum_mul, ← sum_sub_distrib, sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => (hb c).2 x hx)
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have he : dedekindZeta_residue K = B :=
    tendsto_nhds_unique (idealA_limit K) (limit_of_estimate (by positivity) h)
  rw [he]
  exact ⟨C,hC,h⟩

theorem idealA_power (K : Type) [Field K] [NumberField K] :
    ∃ a C : ℝ, 0 < a ∧ a < 1 ∧ 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |idealA K x - dedekindZeta_residue K * x| ≤ C * x ^ (1 - a) := by
  obtain ⟨C,hC,h⟩ := idealA_landau K
  have hd : 1 ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hi := inv_le_one_of_one_le₀ hd
  have hp : 0 < (Module.finrank ℚ K : ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hd)
  refine ⟨(Module.finrank ℚ K : ℝ)⁻¹ / 2, C, by positivity, by linarith, hC, fun x hx => ?_⟩
  exact (h x hx).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hx (by linarith)) hC.le)

end PrimeFactors
