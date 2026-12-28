import PrimeFactors.Kernel

/-! A modular inverse phase, extended by zero when the denominator is not a unit. -/

noncomputable section
namespace PrimeFactors
open scoped Classical

theorem modWave_solution {a q : ℤ} (h : IsCoprime a q) (n : ℤ) :
    ∃ v : ℤ, v * a ≡ n [ZMOD q] := by
  obtain ⟨x, y, hxy⟩ := h
  refine ⟨n * x, Int.modEq_iff_dvd.mpr ⟨n * y, ?_⟩⟩
  calc
    _ = n * (x * a + y * q) - n * x * a := by rw [hxy, mul_one]
    _ = _ := by ring

def modWave (Q : ℕ) (a n : ℤ) : ℂ :=
  if h : IsCoprime a (Q : ℤ) then phase (((modWave_solution h n).choose : ℝ) / Q) else 0

theorem modWave_eq {Q : ℕ} {a n v : ℤ} (hQ : 0 < Q) (h : IsCoprime a (Q : ℤ))
    (hv : v * a ≡ n [ZMOD (Q : ℤ)]) : modWave Q a n = phase ((v : ℝ) / Q) := by
  rw [modWave, dif_pos h]
  let w := (modWave_solution h n).choose
  have hw : w * a ≡ n [ZMOD (Q : ℤ)] := (modWave_solution h n).choose_spec
  have hd : (Q : ℤ) ∣ w - v := by
    apply h.symm.dvd_of_dvd_mul_right
    rw [sub_mul]
    exact (hv.trans hw.symm).dvd
  obtain ⟨k,hk⟩ := hd
  have hk' := congrArg (fun z : ℤ => (z : ℝ)) hk
  push_cast at hk'
  have hr : (w : ℝ) / Q = (v : ℝ) / Q + k := by
    field_simp
    linarith only [hk']
  change phase ((w : ℝ) / Q) = _
  rw [hr, phase, phase, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  push_cast
  ring

theorem modWave_zero {Q : ℕ} {a : ℤ} (h : ¬ IsCoprime a (Q : ℤ)) (n : ℤ) :
    modWave Q a n = 0 := dif_neg h

theorem norm_modWave_le (Q : ℕ) (a n : ℤ) : ‖modWave Q a n‖ ≤ 1 := by
  unfold modWave
  split
  · exact (Complex.norm_exp_ofReal_mul_I _).le
  · simp

def rowV (b j : ℤ) (m G : ℤ → ℤ) (h : ℕ) (i : ℕ × ℕ) (t : ℤ) : ℂ :=
  modWave i.1 (b * m t) ((h : ℤ) * j * (b * i.2 - G t))

end PrimeFactors
