import PrimeFactors.IdealCount
import Mathlib.NumberTheory.LSeries.Convergence

/-! # Dedekind zeta coefficients and prime powers of ideals -/

noncomputable section
namespace PrimeFactors
open NumberField Ideal Real Finset Filter
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

/-- The Dirichlet coefficients in the definition of Dedekind zeta.
The value at zero is ignored by the L-series convention. -/
def idealCoeff (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

/-- Sum of log N(P) over prime powers P^k of norm n. Both the rational
prime under P and the exponent k are at most n. -/
def idealMangoldt (n : ℕ) : ℝ :=
  ∑ p ∈ primeThrough n, ∑ P ∈ overPrime K p, ∑ k ∈ Icc 1 n,
    if absNorm P ^ k = n then log (absNorm P) else 0

@[simp] theorem idealMangoldt_zero : idealMangoldt K 0 = 0 := by simp [idealMangoldt]

theorem idealMangoldt_nonneg (n : ℕ) : 0 ≤ idealMangoldt K n := by
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  split
  · exact log_natCast_nonneg _
  · exact le_rfl

theorem norm_fibre_card {n : ℕ} {x : ℝ} (hn : 1 ≤ n) (h : (n:ℝ) ≤ x) :
    ((idealBox K x).filter fun I => absNorm I = n).card =
      Nat.card {I : Ideal (𝓞 K) // absNorm I = n} := by
  let e : ↥((idealBox K x).filter fun I => absNorm I = n) ≃
      {I : Ideal (𝓞 K) // absNorm I = n} :=
    { toFun := fun I => ⟨I.1, (mem_filter.mp I.2).2⟩
      invFun := fun I => ⟨I.1, mem_filter.mpr ⟨mem_idealBox.mpr
        ⟨mt absNorm_eq_zero_iff.mpr (by rw [I.2]; omega), by rw [I.2]; exact h⟩, I.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem ideal_norm_card_sum {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, Nat.card {I : Ideal (𝓞 K) // absNorm I = n} = (idealBox K x).card := by
  have hmap : Set.MapsTo absNorm (idealBox K x : Set (Ideal (𝓞 K))) (Icc 1 ⌊x⌋₊ : Finset ℕ) := by
    intro I hI
    obtain ⟨hI,hxI⟩ := mem_idealBox.mp hI
    exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (mt absNorm_eq_zero_iff.mp hI), Nat.le_floor hxI⟩
  rw [card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl fun n hn => (norm_fibre_card K (mem_Icc.mp hn).1 ?_).symm
  exact (Nat.le_floor_iff (zero_le_one.trans hx)).mp (mem_Icc.mp hn).2

theorem idealCoeff_sum {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, idealCoeff K n = (idealA K x : ℂ) := by
  rw [idealA, Complex.ofReal_natCast, ← ideal_norm_card_sum K hx, Nat.cast_sum]
  rfl

theorem idealCoeff_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (idealCoeff K) s := by
  obtain ⟨M,_,hM⟩ := idealA_linear K
  apply LSeriesSummable_of_sum_norm_bigO _ zero_le_one hs
  refine Asymptotics.IsBigO.of_bound M ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hsum := ideal_norm_card_sum K (Nat.one_le_cast.mpr hn)
  rw [Nat.floor_natCast] at hsum
  simp only [idealCoeff, Complex.norm_natCast, ← Nat.cast_sum, hsum, Real.rpow_one,
    Real.norm_natCast]
  exact hM n (Nat.cast_nonneg _)

theorem idealCoeff_abscissa : LSeries.abscissaOfAbsConv (idealCoeff K) ≤ (1 : ℝ) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (fun _ hy => idealCoeff_summable K (by simpa using hy))

end PrimeFactors
