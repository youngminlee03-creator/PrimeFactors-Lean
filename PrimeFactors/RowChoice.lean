import PrimeFactors.Rows
import PrimeFactors.Parametrization
import PrimeFactors.BoxScales

/-! Choosing a finite list of rows for the actual roots modulo p. -/
noncomputable section
namespace PrimeFactors
open Finset Real NumberField Polynomial
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {d : ℕ} {B c M : ℝ}
    {θ : 𝓞 K} {F : ℤ[X]}

/-- A row is determined by the polynomial for u and the integer j.
For a negative leading coefficient we change the signs of g and D. -/
def shortRow (θ : 𝓞 K) (a : ℤ) (U : ℤ[X]) (j : ℤ) : Parameters where
  b := a.natAbs * (shortDenominator θ U).natAbs
  j := j
  m := fun t => Algebra.norm ℤ ((t : 𝓞 K) + aeval θ U)
  G := fun t => a.sign * (shortCramer θ U).eval (-t)

theorem row_den_eq {a : ℤ} {U : ℤ[X]} {j : ℤ} (h : 0 < shortDenominator θ U) :
    ((shortRow θ a U j).b : ℤ) = a * (a.sign * shortDenominator θ U) := by
  rw [shortRow, Nat.cast_mul, Int.natCast_natAbs (shortDenominator θ U), abs_of_pos h,
    ← mul_assoc, mul_comm a a.sign, Int.sign_mul_self]

theorem height_power (d : ℕ) (B : ℝ) :
    B ^ (d.choose 2) = B ^ (((width d : ℝ) - 2) / 2) := by
  rw [← rpow_natCast, Nat.choose_two_right, Nat.cast_div_charZero
    (even_iff_two_dvd.mp (Nat.even_mul_pred_self d)), width]
  push_cast
  ring_nf

theorem shortRow_size {p : ℕ} {a r t j : ℤ} {U : ℤ[X]}
    (ha : a ≠ 0) (h : ShortParameters θ d B p (a*r) c M t j U) :
    let R := shortRow θ a U j
    0 < R.b ∧ (R.b : ℝ) ≤ (a.natAbs : ℝ) * M * B ^ (((width d : ℝ)-2)/2) ∧
    |(R.G t : ℝ)| ≤ M * B ^ (((width d : ℝ)-2)/2) ∧
    (R.b : ℤ) * r ≡ R.G t [ZMOD (p:ℤ)] := by
  have hD := h.denom_pos
  have hsize := h.size
  rw [height_power] at hsize
  have hab := abs_nonneg (((shortCramer θ U).eval (-t) : ℤ) : ℝ)
  have hD' : (0:ℝ) < shortDenominator θ U := by exact_mod_cast hD
  refine ⟨Nat.mul_pos (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr hD.ne'),?_,?_,?_⟩
  · change ((a.natAbs * (shortDenominator θ U).natAbs : ℕ) : ℝ) ≤ _
    simp only [Nat.cast_mul, Int.cast_natAbs, Int.cast_abs, abs_of_pos hD', mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  · change |((a.sign * (shortCramer θ U).eval (-t) : ℤ) : ℝ)| ≤ _
    rw [Int.cast_mul, abs_mul, ← Int.cast_abs, Int.abs_sign_of_ne_zero ha, Int.cast_one, one_mul]
    exact (le_add_of_nonneg_left hD'.le).trans hsize
  · rw [row_den_eq hD, Int.modEq_iff_dvd]
    convert dvd_mul_of_dvd_right h.congruence a.sign using 1
    change a.sign * _ - _ = _
    ring

theorem enumerate_rows {α β : Type} [DecidableEq β] [Inhabited β] (s : Finset α) (f : α → β) :
    ∃ (row : ℕ → β) (idx : α → ℕ),
      (∀ x ∈ s, idx x < (s.image f).card ∧ row (idx x) = f x) ∧
      ∀ l ∈ range (s.image f).card, ∃ x ∈ s, row l = f x := by
  let t := s.image f
  let e := t.equivFin
  let row := fun l : ℕ => if hl : l < t.card then (e.symm ⟨l,hl⟩).val else default
  let idx := fun x => if hx : f x ∈ t then (e ⟨f x,hx⟩).val else 0
  refine ⟨row,idx,?_,?_⟩
  · intro x hx
    have hm : f x ∈ t := mem_image_of_mem f hx
    have hlt : idx x < t.card := by
      rw [show idx x = _ from dif_pos hm]
      exact (e ⟨f x,hm⟩).isLt
    refine ⟨hlt,?_⟩
    rw [show row (idx x) = _ from dif_pos hlt]
    have hfin : (⟨idx x,hlt⟩ : Fin t.card) = e ⟨f x,hm⟩ := Fin.ext (dif_pos hm)
    rw [hfin, Equiv.symm_apply_apply]
  · intro l hl
    have hl' := mem_range.mp hl
    obtain ⟨x,hx,he⟩ := mem_image.mp (e.symm ⟨l,hl'⟩).property
    exact ⟨x,hx,(show row l = _ from dif_pos hl').trans he.symm⟩

theorem time_mem {t : ℤ} (h : |(t : ℝ)| ≤ 2*B) : t ∈ correlationInterval B := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  exact Finset.mem_Icc.mpr ⟨neg_le.mp (Int.le_floor.mpr (by rw [Int.cast_neg]; linarith)), Int.le_floor.mpr hu⟩

def fromShort (θ : 𝓞 K) (a : ℤ) (d : ℕ) (B c M : ℝ) (R : Parameters) : Prop :=
  ∃ (p : ℕ) (r t j : ℤ) (U : ℤ[X]),
    ShortParameters θ d B p (a*r) c M t j U ∧ R = shortRow θ a U j

def rowCoeff (d : ℕ) (c : ℝ) : ℝ := 5 ^ (d-1) * (2*c + 1)

theorem index_rows {s : Finset Sample} {a : ℤ} (hd : 2 ≤ d) (ha : a ≠ 0) (hB : 1 ≤ B)
    (hc : 0 ≤ c) (h : ∀ x ∈ s.image leftRoot,
      ∃ (t j : ℤ) (U : ℤ[X]), ShortParameters θ d B x.1 (a*x.2) c M t j U) :
    ∃ A : Assignment, A.fits s B M d ∧
      (A.n : ℝ) ≤ rowCoeff d c * B ^ ((d : ℝ)-1) ∧
      ∀ l ∈ range A.n, fromShort θ a d B c M (A.row l) := by
  choose! t j U hu using h
  let L := s.image leftRoot
  let f := fun x => (U x,j x)
  obtain ⟨row,ix,hix,hrow⟩ := enumerate_rows L f
  let A : Assignment := ⟨(L.image f).card, fun l => shortRow θ a (row l).1 (row l).2, ix, t⟩
  refine ⟨A,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hl,he⟩ := hix x hx
    have hS := hu x hx
    obtain ⟨hb,_,hg,hmod⟩ := shortRow_size ha hS
    simp only [A,he,f]
    exact ⟨hl,time_mem hS.t_bound,hb,hS.j_ne,hS.norm_eq,hmod,hg⟩
  · refine short_rows_card U U j hd hB hc
      (fun i hi => ⟨(hu i hi).degree,(hu i hi).coeff_bound⟩) ?_ (fun i hi => (hu i hi).j_bound)
    intro x hx y hy he
    simpa only [(hu x hx).zero_coeff, (hu y hy).zero_coeff, map_zero, sub_zero] using he
  · intro l hl
    obtain ⟨x,hx,he⟩ := hrow l hl
    refine ⟨x.1,x.2,t x,j x,U x,hu x hx,?_⟩
    simp only [A,he,f]

end PrimeFactors
