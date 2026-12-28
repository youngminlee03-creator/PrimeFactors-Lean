import PrimeFactors.ShortLocal
import PrimeFactors.RowChoice
import PrimeFactors.RightCount
import PrimeFactors.CRTFactors

/-!
# Uniform row bounds

The lower scale of each occupied box tends to infinity. Hence every
prime in its right-hand moduli avoids the exceptional characteristics of
the splitting field and exceeds both the frequency and the norm cofactor.
-/

noncomputable section
namespace PrimeFactors
open Finset Real Filter NumberField Polynomial

theorem row_bounds_eventually {K : Type} [Field K] [NumberField K] {θ : 𝓞 K}
    {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hmin : minpoly ℤ θ = F.integralNormalization)
    (hθdeg : (minpoly ℤ θ).natDegree = d) (c M C : ℝ) (hM : 0 < M)
    (hC : (F.leadingCoeff.natAbs : ℝ) * M ≤ C) (hC' : 2 * (d : ℝ) ^ width d ≤ C) :
    ∀ᶠ X : ℝ in atTop, ∀ b ∈ boxes (samples F d X) X, ∀ h : ℕ, 1 ≤ h →
      (h : ℝ) ≤ boxB d X b ^ saving d → ∀ (a : Assignment) (l : ℕ),
      fromShort θ F.leadingCoeff d (boxB d X b) c M (a.row l) →
      (a.makeRow (block (samples F d X) X b) h l).bounds d (boxB d X b) (boxY d X b)
        C RationalData ∧
      ∀ i ∈ a.rightSet (block (samples F d X) X b) l, ∀ q ∈ i.1.primeFactors,
        let R := a.row l
        SplitFactor q d (localV R.b R.j R.m R.G h i q) := by
  obtain ⟨N, hlocal⟩ := eventually_atTop.mp (short_local hd hdeg hθ hmin hθdeg)
  have hsc := scale_pos_cast d
  have hδ := delta_pos d
  have hL : 0 < lowerExp d := by unfold lowerExp; positivity
  have hL' : 0 < 2 * lowerExp d := by positivity
  have hlim := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.48)).comp
    (tendsto_rpow_atTop hL')
  have ha : F.leadingCoeff ≠ 0 := by
    apply leadingCoeff_ne_zero.mpr
    intro hz
    rw [hz, natDegree_zero] at hdeg
    omega
  have hC0 : 0 ≤ C := (mul_nonneg (Nat.cast_nonneg _) hM.le).trans hC
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop 3,
    (tendsto_rpow_atTop hL).eventually (eventually_gt_atTop (F.leadingCoeff.natAbs : ℝ)),
    hlim.eventually (eventually_gt_atTop (max c (N : ℝ)))] with X hx hl hlarge hbig
  intro b hb h hh hf a l hshort
  obtain ⟨p, r, t, j, U, hpar, he⟩ := hshort
  let s := block (samples F d X) X b
  let R := a.row l
  have hfloor := boxB_floor hd hx b
  have hB := (one_lt_rpow hx hL').trans_le hfloor
  have hY : 0 ≤ boxY d X b :=
    (rpow_pos_of_pos (zero_lt_one.trans hx) _).le.trans (le_max_right _ _)
  have hqmin : max c (N : ℝ) < boxB d X b ^ (0.48 : ℝ) :=
    hbig.trans_le (rpow_le_rpow (by positivity) hfloor (by norm_num))
  have hhq : (h : ℝ) < boxB d X b ^ (0.48 : ℝ) :=
    hf.trans_lt (rpow_lt_rpow_of_exponent_lt hB
      ((saving_bounds d).2.trans_lt (by norm_num)))
  have hidx (i : RootPair) (hi : i ∈ a.rightSet s l) :
      Squarefree i.1 ∧ i.1.primeFactors.card = width d ∧
      (∀ q ∈ i.1.primeFactors, boxB d X b ^ (0.48 : ℝ) ≤ (q : ℝ) ∧
        (q : ℝ) ≤ boxB d X b ^ (0.52 : ℝ)) ∧
      (∀ q ∈ i.1.primeFactors, SplitFactor q d (localV R.b R.j R.m R.G h i q)) := by
    obtain ⟨hi', hcop⟩ := mem_filter.mp hi
    obtain ⟨hsq, hcard, hq, hroot, _⟩ := right_root_data hd hdeg hx hl hlarge hi'
    refine ⟨hsq, hcard, hq, ?_⟩
    intro q hmem
    have hlo := (hq q hmem).1
    have hNq : N < q := Nat.cast_lt (α := ℝ) |>.mp
      (((le_max_right _ _).trans_lt hqmin).trans_le hlo)
    have hh' : ¬ q ∣ h := Nat.not_dvd_of_pos_of_lt hh
      (Nat.cast_lt (α := ℝ) |>.mp (hhq.trans_le hlo))
    have hj : ¬ (q : ℤ) ∣ j := by
      rw [Int.natCast_dvd]
      apply Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hpar.j_ne)
      apply Nat.cast_lt (α := ℝ) |>.mp
      rw [Int.cast_natAbs, Int.cast_abs]
      exact (hpar.j_bound.trans_lt ((le_max_left _ _).trans_lt hqmin)).trans_le hlo
    unfold R
    rw [he] at hcop ⊢
    exact hlocal q hNq.le (Nat.prime_of_mem_primeFactors hmem) hpar i h hroot hsq hmem
      hcop hh' hj
  obtain ⟨hcount, hfiber⟩ := rightSet_counts (b := b) hd hdeg hx hl hlarge a h l
  have hdc : (d : ℝ) ^ width d ≤ C :=
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans hC'
  refine ⟨?_, fun i hi => (hidx i hi).2.2.2⟩
  refine ⟨?_, hcount.trans (mul_le_mul_of_nonneg_right hC' hY), ?_, ?_, ?_, ?_⟩
  · change ((range (a.row l).b).card : ℝ) ≤ _
    rw [card_range, he]
    refine box_parameter_bound hd hx hl hC0 hb ?_
    exact (shortRow_size ha hpar).2.1.trans
      (mul_le_mul_of_nonneg_right hC (rpow_nonneg (zero_le_one.trans hB.le) _))
  · intro k _ x _
    change ‖a.coeff s h l k x‖ ≤ 1
    unfold Assignment.coeff
    split
    · exact norm_modWave_le _ _ _
    · simp
  · exact fun _ _ _ _ _ _ => norm_modWave_le _ _ _
  · exact fun k hk i hi => (hfiber k hk i hi).trans hdc
  · intro k _ i hi i' hi' hne
    obtain ⟨hs, hc, hq, hw⟩ := hidx i (mem_filter.mp hi).1
    obtain ⟨hs', hc', hq', hw'⟩ := hidx i' (mem_filter.mp hi').1
    exact rationalData_rowV hne hs hs' hc hc' hq hq' hw hw'

end PrimeFactors
