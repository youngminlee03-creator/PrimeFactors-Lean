import PrimeFactors.IdealBase
import Mathlib.NumberTheory.NumberField.DedekindZeta

/-! Counts of nonzero integral ideals, and the sum of their logarithmic norms. -/
noncomputable section
namespace PrimeFactors
open NumberField Ideal Real Finset Filter Topology
open scoped Classical nonZeroDivisors

variable (K : Type) [Field K] [NumberField K]

theorem idealA_limit :
    Tendsto (fun x : ℝ => idealA K x / x) atTop (𝓝 (dedekindZeta_residue K)) := by
  refine (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).congr (fun x => ?_)
  let e : {I : (Ideal (𝓞 K))⁰ // (absNorm I.1 : ℝ) ≤ x} ≃ ↥(idealBox K x) :=
    { toFun := fun I => ⟨I.1.1, mem_idealBox.mpr
        ⟨mem_nonZeroDivisors_iff_ne_zero.mp I.1.2, I.2⟩⟩
      invFun := fun I => ⟨⟨I.1, mem_nonZeroDivisors_iff_ne_zero.mpr (mem_idealBox.mp I.2).1⟩,
        (mem_idealBox.mp I.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

theorem idealA_mono : Monotone (idealA K) := by
  intro x y h
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro I hi
  exact mem_idealBox.mpr ⟨(mem_idealBox.mp hi).1,(mem_idealBox.mp hi).2.trans h⟩

theorem idealA_nonneg (x : ℝ) : 0 ≤ idealA K x := Nat.cast_nonneg _

theorem idealA_zero {x : ℝ} (hx : x < 1) : idealA K x = 0 := by
  have h : idealBox K x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro I hi
    obtain ⟨hi, hn⟩ := mem_idealBox.mp hi
    have h1 : 1 ≤ (Ideal.absNorm I : ℝ) :=
      Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hi))
    exact hx.not_ge (h1.trans hn)
  simp [idealA,h]

theorem idealA_linear : ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, 0 ≤ x → idealA K x ≤ M * x := by
  let c := dedekindZeta_residue K
  have hc : 0 < c := dedekindZeta_residue_pos K
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((idealA_limit K).eventually_lt_const
    (show c < c+1 by linarith))
  have ht := idealA_nonneg K T
  refine ⟨idealA K T + (c+1),by linarith,?_⟩
  intro x hx
  by_cases h : x < 1
  · rw [idealA_zero K h]
    positivity
  have hx0 : 0 < x := by linarith
  rcases le_total x T with h1 | h1
  · exact (idealA_mono K h1).trans ((le_add_of_nonneg_right (by positivity : 0 ≤ c+1)).trans
      (le_mul_of_one_le_right (by positivity) (le_of_not_gt h)))
  · exact ((div_lt_iff₀ hx0).mp (hT x h1)).le.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ht) hx)

def logIdealSum (x : ℝ) := ∑ I ∈ idealBox K x, log (absNorm I)

theorem logIdeal_upper {x : ℝ} (hx : 1 < x) :
    logIdealSum K x / (x * log x) ≤ idealA K x / x := by
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  rw [← div_div, div_le_iff₀ hl, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hx0.le
  rw [idealA, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun I hI => log_le_log ?_ (mem_idealBox.mp hI).2
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mem_idealBox.mp hI).1))

theorem logIdeal_lower {x y : ℝ} (hy : 1 < y) (hxy : y ≤ x) :
    (idealA K x - idealA K y) * log y ≤ logIdealSum K x := by
  have hsub : idealBox K y ⊆ idealBox K x := fun I hi =>
    mem_idealBox.mpr ⟨(mem_idealBox.mp hi).1,(mem_idealBox.mp hi).2.trans hxy⟩
  have hcard : idealA K x - idealA K y = (((idealBox K x \ idealBox K y).card) : ℝ) := by
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
    rfl
  rw [hcard, ← nsmul_eq_mul, ← sum_const, logIdealSum, ← sum_sdiff hsub]
  refine le_add_of_le_of_nonneg (sum_le_sum ?_) (sum_nonneg fun _ _ => log_natCast_nonneg _)
  intro I hi
  obtain ⟨hI,hnot⟩ := mem_sdiff.mp hi
  apply log_le_log (zero_lt_one.trans hy)
  exact le_of_not_gt fun h => hnot (mem_idealBox.mpr ⟨(mem_idealBox.mp hI).1,h.le⟩)

theorem logIdeal_limit :
    Tendsto (fun x : ℝ => logIdealSum K x / (x * log x)) atTop (𝓝 (dedekindZeta_residue K)) := by
  let y := fun x : ℝ => x / log x
  have ht : Tendsto y atTop atTop := by
    apply tendsto_atTop.2
    intro M
    let A := max M 1
    have hM : M ≤ A := le_max_left _ _
    have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
    filter_upwards [isLittleO_log_id_atTop.tendsto_div_nhds_zero.eventually_lt_const
      (one_div_pos.mpr hA), eventually_gt_atTop (1 : ℝ)] with x h hx
    apply hM.trans
    apply (le_div_iff₀ (log_pos hx)).mpr
    simpa only [id_eq, one_mul, mul_one, mul_comm] using
      ((div_lt_div_iff₀ (zero_lt_one.trans hx) hA).mp h).le
  have hc := idealA_limit K
  have hsmall : Tendsto (fun x => idealA K (y x) / x) atTop (𝓝 0) := by
    refine ((hc.comp ht).div_atTop tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    simp only [Function.comp_apply, y, div_div, div_mul_cancel₀ _ (log_pos hx).ne']
  have hratio : Tendsto (fun x => log (y x) / log x) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1:ℝ)) |>.sub
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    simp only [Function.comp_apply, y, id_eq, log_div (zero_lt_one.trans hx).ne'
      (log_pos hx).ne', sub_div, div_self (log_pos hx).ne']
  have h := (hc.sub hsmall).mul hratio
  rw [sub_zero, mul_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hc ?_ ?_
  · filter_upwards [ht.eventually (eventually_gt_atTop 1),
      tendsto_log_atTop.eventually (eventually_ge_atTop 1),
      eventually_gt_atTop (1:ℝ)] with x hy hl hx
    have hx0 := zero_lt_one.trans hx
    have hle : y x ≤ x := div_le_self hx0.le hl
    rw [← sub_div, div_mul_div_comm]
    exact div_le_div_of_nonneg_right (logIdeal_lower K hy hle) (by positivity)
  · exact (eventually_gt_atTop (1:ℝ)).mono fun _ hx => logIdeal_upper K hx

end PrimeFactors
