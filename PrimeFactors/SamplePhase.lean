import PrimeFactors.PhaseSplit
import PrimeFactors.Scales

/-! Local phase error for one root in a rectangle. -/
noncomputable section
namespace PrimeFactors
open Real Finset

/-- The modular conditions on a retained sample in §3.
The variable b is aD, G is g(-t), and z is the product of the two phases. -/
def PhaseData (d : ℕ) (B C : ℝ) (h : ℕ) (i : Sample) (z : ℂ) : Prop :=
  let p := (i.1.1 : ℤ)
  let Q := ((∏ q ∈ i.1.2, q : ℕ) : ℤ)
  let ν := (i.2 : ℤ)
  ∃ b j s G r m u v : ℤ,
    1 ≤ b ∧ IsCoprime b p ∧ IsCoprime b Q ∧ IsCoprime p Q ∧ IsCoprime j Q ∧
    m = j * p ∧ s ≡ Q [ZMOD b] ∧ b * ν ≡ G [ZMOD p] ∧ ν ≡ r [ZMOD Q] ∧
    u * s * p ≡ -((h : ℤ) * G) [ZMOD b] ∧
    v * b * m ≡ (h : ℤ) * j * (b * r - G) [ZMOD Q] ∧
    |(G : ℝ)| ≤ C * B ^ (((width d : ℝ) - 2) / 2) ∧
    z = phase ((u : ℝ) / b) * phase ((v : ℝ) / Q)

theorem phaseData_bound {d : ℕ} {B C : ℝ} {h : ℕ} {i : Sample} {z : ℂ}
    (hd : 2 ≤ d) (hB : 1 ≤ B) (hC : 1 ≤ C) (hh : (h : ℝ) ≤ B ^ saving d)
    (hp : B ^ d ≤ pCoord i) (hq : B ^ (((width d : ℝ)-2)/2) ≤ qCoord i)
    (hdata : PhaseData d B C h i z) :
    ‖phase ((h : ℝ) * location i) - z‖ ≤ 2 * π * (C / B ^ (0.48 : ℝ)) := by
  obtain ⟨b,j,s,G,r,m,u,v,hb,hbp,hbQ,hpQ,hjQ,hm,hs,hνp,hνQ,hu,hv,hG,rfl⟩ := hdata
  have hB0 := zero_lt_one.trans_le hB
  have hC0 := zero_lt_one.trans_le hC
  have hp' := (pow_pos hB0 d).trans_le hp
  have hq' := (rpow_pos_of_pos hB0 _).trans_le hq
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 := zero_lt_one.trans_le hbr
  have hpn : (i.1.1 : ℤ) ≠ 0 := by unfold pCoord at hp'; exact_mod_cast hp'.ne'
  have hqn : ((∏ q ∈ i.1.2, q : ℕ) : ℤ) ≠ 0 := by unfold qCoord at hq'; exact_mod_cast hq'.ne'
  have he := phase_split_error (by omega : b ≠ 0) hpn hqn hbp hbQ hpQ hjQ hm hs hνp hνQ hu hv
  simp only [Int.cast_natCast] at he
  rw [location, mCoord, modulus, Nat.cast_mul, ← mul_div_assoc]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change |(h : ℝ) * G / ((b : ℝ) * pCoord i * qCoord i)| ≤ _
  rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg h),
    abs_of_pos (by positivity : 0 < (b : ℝ) * pCoord i * qCoord i)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hG' := hG.trans (mul_le_mul_of_nonneg_left hq hC0.le)
  have hhp : (h : ℝ) * B ^ (0.48 : ℝ) ≤ (b : ℝ) * pCoord i := by
    refine le_trans (mul_le_mul_of_nonneg_right hh (by positivity)) ?_
    rw [← rpow_add hB0]
    refine le_trans ?_ (hp.trans (le_mul_of_one_le_left hp'.le hbr))
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le hB
    linarith [(saving_bounds d).2, (show 2 ≤ (d : ℝ) by exact_mod_cast hd)]
  calc
    _ = |(G : ℝ)| * ((h : ℝ) * B ^ (0.48 : ℝ)) := by ring
    _ ≤ C * qCoord i * ((b : ℝ) * pCoord i) :=
      mul_le_mul hG' hhp (by positivity) (by positivity)
    _ = _ := by ring

end PrimeFactors
