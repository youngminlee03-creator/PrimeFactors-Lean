import PrimeFactors.Kernel

/-!
# CRT factorization of the phase in Lemma 3.2

Write b = aD, G = g(−t), m = mᵤ(t) = jp. The two congruences for u and v
specify the arguments of the local phases without choosing representatives
for modular inverses. In particular u is determined modulo b by s, p, h and G.
-/

noncomputable section
namespace PrimeFactors
open Real

private lemma solve_linear_residue {a q : ℤ} (hc : IsCoprime a q) (w : ℤ) :
    ∃ u : ℤ, u * a ≡ w [ZMOD q] := by
  obtain ⟨t, r, hr⟩ := hc
  refine ⟨w * t, Int.modEq_iff_dvd.mpr ⟨w * r, ?_⟩⟩
  calc
    w - w * t * a = w * (t * a + r * q) - w * t * a := by rw [hr, mul_one]
    _ = q * (w * r) := by ring

variable {b p Q j s G h ν r m u v : ℤ}

/-- Both modular arguments exist. The first congruence does not involve r. -/
theorem phase_split_residues (hbp : IsCoprime b p) (hbQ : IsCoprime b Q)
    (hpQ : IsCoprime p Q) (hjQ : IsCoprime j Q) (hm : m = j * p)
    (hs : s ≡ Q [ZMOD b]) (h G : ℤ) :
    (∃ u : ℤ, u * s * p ≡ -(h * G) [ZMOD b]) ∧
    (∀ r : ℤ, ∃ v : ℤ, v * b * m ≡ h * j * (b * r - G) [ZMOD Q]) := by
  obtain ⟨t, ht⟩ := hs.dvd
  have hsb : IsCoprime s b := by
    have he : Q = s + b * t := by rw [← ht]; ring
    rw [he] at hbQ
    exact hbQ.symm.of_add_mul_left_left
  constructor
  · obtain ⟨u, hu⟩ := solve_linear_residue (hsb.mul_left hbp.symm) (-(h * G))
    exact ⟨u, by rwa [mul_assoc]⟩
  · intro r
    have hmq : IsCoprime m Q := hm.symm ▸ hjQ.mul_left hpQ
    obtain ⟨v, hv⟩ := solve_linear_residue (hbQ.mul_left hmq) (h * j * (b * r - G))
    exact ⟨v, by rwa [mul_assoc v]⟩

/-- After clearing denominators the numerator is zero modulo b, p and Q.
Only the last congruence requires cancellation of j. -/
theorem phase_split_dvd (hbp : IsCoprime b p) (hbQ : IsCoprime b Q)
    (hpQ : IsCoprime p Q) (hjQ : IsCoprime j Q) (hm : m = j * p)
    (hs : s ≡ Q [ZMOD b]) (hνp : b * ν ≡ G [ZMOD p]) (hνQ : ν ≡ r [ZMOD Q])
    (hu : u * s * p ≡ -(h * G) [ZMOD b])
    (hv : v * b * m ≡ h * j * (b * r - G) [ZMOD Q]) :
    b * p * Q ∣ b * h * ν - h * G - u * p * Q - v * b * p := by
  apply (hbQ.mul_left hpQ).mul_dvd
  · apply hbp.mul_dvd
    · obtain ⟨t, ht⟩ := hs.dvd
      obtain ⟨w, hw⟩ := hu.dvd
      refine ⟨h * ν - v * p + w - u * p * t, ?_⟩
      calc
        _ = b * (h * ν - v * p) + (-(h * G) - u * s * p) - u * p * (Q - s) := by ring
        _ = _ := by rw [ht, hw]; ring
    · obtain ⟨t, ht⟩ := hνp.symm.dvd
      refine ⟨h * t - u * Q - v * b, ?_⟩
      calc
        _ = h * (b * ν - G) - p * (u * Q + v * b) := by ring
        _ = _ := by rw [ht]; ring
  · apply hjQ.symm.dvd_of_dvd_mul_left
    obtain ⟨t, ht⟩ := hνQ.symm.dvd
    obtain ⟨w, hw⟩ := hv.dvd
    rw [hm] at hw
    refine ⟨j * b * h * t + w - j * u * p, ?_⟩
    calc
      _ = j * b * h * (ν - r) + (h * j * (b * r - G) - v * b * (j * p)) -
          Q * (j * u * p) := by ring
      _ = _ := by rw [ht, hw]; ring

private lemma phase_three_add_int {x a c d : ℝ} (t : ℤ) (he : x = a + c + d + t) :
    phase x = phase a * phase c * phase d := by
  rw [phase, phase, phase, phase, ← Complex.exp_add, ← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int]
  refine ⟨t, ?_⟩
  rw [he]
  push_cast
  ring

/-- Exact splitting into the small phase, the residue-class weight and the
Q-phase. Only nonvanishing of the three real denominators is needed. -/
theorem phase_split (hb : b ≠ 0) (hp : p ≠ 0) (hQ : Q ≠ 0)
    (hbp : IsCoprime b p) (hbQ : IsCoprime b Q) (hpQ : IsCoprime p Q)
    (hjQ : IsCoprime j Q) (hm : m = j * p) (hs : s ≡ Q [ZMOD b])
    (hνp : b * ν ≡ G [ZMOD p]) (hνQ : ν ≡ r [ZMOD Q])
    (hu : u * s * p ≡ -(h * G) [ZMOD b])
    (hv : v * b * m ≡ h * j * (b * r - G) [ZMOD Q]) :
    phase ((h : ℝ) * ν / ((p : ℝ) * Q)) =
      phase ((h : ℝ) * G / ((b : ℝ) * p * Q)) * phase ((u : ℝ) / b) * phase ((v : ℝ) / Q) := by
  obtain ⟨t, ht⟩ := phase_split_dvd hbp hbQ hpQ hjQ hm hs hνp hνQ hu hv
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ
  apply phase_three_add_int t
  have he := congrArg (fun z : ℤ => (z : ℝ)) ht
  push_cast at he
  field_simp
  linarith only [he]

/-- The chord of the unit circle is no longer than the corresponding arc. -/
theorem phase_sub_one_bound (x : ℝ) : ‖phase x - 1‖ ≤ 2 * π * |x| := by
  let t := π * x
  have he : Complex.exp ((t : ℂ) * Complex.I) *
      (Complex.exp (-(t : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)) =
      1 - phase x := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, neg_mul, add_neg_cancel,
      Complex.exp_zero, ← add_mul, ← Complex.ofReal_add, show t + t = 2 * π * x by unfold t; ring]
    rfl
  calc
    _ = 2 * |Real.sin t| := by
      rw [norm_sub_rev, ← he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sin, Complex.sin,
        norm_div, norm_mul, Complex.norm_I, Complex.norm_ofNat]
      ring
    _ ≤ 2 * |t| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = _ := by rw [show t = π * x from rfl, abs_mul, abs_of_nonneg Real.pi_nonneg, mul_assoc]

/-- The error in Lemma 3.2 when the first factor is replaced by 1. -/
theorem phase_split_error (hb : b ≠ 0) (hp : p ≠ 0) (hQ : Q ≠ 0)
    (hbp : IsCoprime b p) (hbQ : IsCoprime b Q) (hpQ : IsCoprime p Q)
    (hjQ : IsCoprime j Q) (hm : m = j * p) (hs : s ≡ Q [ZMOD b])
    (hνp : b * ν ≡ G [ZMOD p]) (hνQ : ν ≡ r [ZMOD Q])
    (hu : u * s * p ≡ -(h * G) [ZMOD b])
    (hv : v * b * m ≡ h * j * (b * r - G) [ZMOD Q]) :
    ‖phase ((h : ℝ) * ν / ((p : ℝ) * Q)) - phase ((u : ℝ) / b) * phase ((v : ℝ) / Q)‖ ≤
      2 * π * |(h : ℝ) * G / ((b : ℝ) * p * Q)| := by
  have hu₁ : ‖phase ((u : ℝ) / b)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hv₁ : ‖phase ((v : ℝ) / Q)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [phase_split hb hp hQ hbp hbQ hpQ hjQ hm hs hνp hνQ hu hv,
    ← sub_mul, ← sub_one_mul, norm_mul, norm_mul, hu₁, hv₁, mul_one, mul_one]
  exact phase_sub_one_bound _

end PrimeFactors
