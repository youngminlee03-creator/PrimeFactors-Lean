import PrimeFactors.IdealMangoldtSum
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Deriv

/-! # Dirichlet series of the ideal von Mangoldt coefficients -/

noncomputable section
namespace PrimeFactors
open NumberField Ideal Real Finset
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

theorem idealCoeff_normSlice {n : ℕ} (hn : 0 < n) :
    idealCoeff K n = ((normSlice K n).card : ℂ) := by
  rw [normSlice_card K hn]
  rfl

theorem idealCoeff_logMul {n : ℕ} (hn : 0 < n) :
    LSeries.logMul (idealCoeff K) n = ((log n * (normSlice K n).card : ℝ) : ℂ) := by
  rw [LSeries.logMul, idealCoeff_normSlice K hn, Complex.ofReal_mul,
    Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_natCast]

theorem idealMangoldt_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (idealMangoldt K n : ℂ)) s := by
  have h := LSeriesSummable_logMul_of_lt_re
    ((idealCoeff_abscissa K).trans_lt (EReal.coe_lt_coe_iff.mpr hs)) (s := s)
  apply Summable.of_norm_bounded h.norm
  intro n
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split
  · exact le_rfl
  next hn =>
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [idealCoeff_logMul K (Nat.pos_of_ne_zero hn), Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (idealMangoldt_nonneg K n)]
    exact (idealMangoldt_le_log_mul K n).trans (le_abs_self _)

theorem idealMangoldt_convolution_complex {n : ℕ} (hn : 0 < n) :
    LSeries.convolution (fun m => (idealMangoldt K m : ℂ)) (idealCoeff K) n =
      LSeries.logMul (idealCoeff K) n := by
  rw [idealCoeff_logMul K hn, ← idealMangoldt_convolution K hn, Complex.ofReal_sum,
    LSeries.convolution_def]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal (fun a b =>
      (idealMangoldt K a : ℂ) * idealCoeff K b)]
  refine sum_congr rfl fun m hm => ?_
  have hm' := Nat.div_pos (Nat.le_of_dvd hn (Nat.mem_divisors.mp hm).1)
    (Nat.pos_of_mem_divisors hm)
  rw [idealCoeff_normSlice K hm', Complex.ofReal_mul, Complex.ofReal_natCast]

theorem idealMangoldt_mul {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (idealMangoldt K n : ℂ)) s * dedekindZeta K s =
      -deriv (dedekindZeta K) s := by
  change LSeries _ s * LSeries (idealCoeff K) s = -deriv (LSeries (idealCoeff K)) s
  rw [← LSeries_convolution' (idealMangoldt_summable K hs) (idealCoeff_summable K hs),
    LSeries_deriv ((idealCoeff_abscissa K).trans_lt (EReal.coe_lt_coe_iff.mpr hs)), neg_neg]
  exact LSeries_congr (fun hn => idealMangoldt_convolution_complex K
    (Nat.pos_of_ne_zero hn)) s

end PrimeFactors
