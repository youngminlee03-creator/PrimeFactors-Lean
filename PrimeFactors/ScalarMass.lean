import PrimeFactors.ScalarPoles

/-!
# Averaging the shift mass over the scalar

Multiplicative differences commute with taking natural powers. Consequently
the same scalar can be used at every stage of the differencing procedure,
and the first-moment estimate applies to each list of nonzero shifts.
-/

noncomputable section
namespace PrimeFactors
open Finset

theorem mulDiff_pow (v : ℤ) (W : ℤ → ℂ) (a : ℕ) :
    mulDiff v (fun t => W t ^ a) = fun t => mulDiff v W t ^ a := by
  funext t
  rw [mulDiff, mulDiff, map_pow, mul_pow]

theorem shiftMass_average {p k : ℕ} {C : ℝ} (hC : 0 ≤ C) (W : ℤ → ℂ)
    (hall : ∀ vs : List ℤ, vs.length = k → (∀ v ∈ vs, ¬ (p : ℤ) ∣ v) →
      (∑ a ∈ Ico 1 p, ‖∑ i ∈ range p, iterDiff vs W (i : ℤ) ^ a‖) ≤ C) :
    (∑ a ∈ Ico 1 p, shiftMass p k (fun t => W t ^ a)) ≤ (p : ℝ)^k * C := by
  induction k generalizing W with
  | zero =>
    rw [pow_zero, one_mul]
    exact hall [] rfl (by simp)
  | succ k ih =>
    simp only [shiftMass_succ, mulDiff_pow]
    rw [sum_comm]
    calc
      _ ≤ ∑ _ ∈ Ico 1 p, (p : ℝ)^k * C := by
        refine sum_le_sum fun v hv => ih (mulDiff (v : ℤ) W) ?_
        intro vs hlen hvs
        refine hall ((v : ℤ) :: vs) (by rw [List.length_cons, hlen]) ?_
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · obtain ⟨hv₁,hv₂⟩ := mem_Ico.mp hv
          exact mt Int.natCast_dvd_natCast.mp (Nat.not_dvd_of_pos_of_lt hv₁ hv₂)
        · exact hvs z hz
      _ ≤ (p : ℝ) * ((p : ℝ)^k * C) := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le p 1)) (by positivity)
      _ = _ := by rw [pow_succ', mul_assoc]

theorem scalar_mass_bound {p d : ℕ} {W : ℤ → ℂ} (hp : p.Prime) (hd : 2 ≤ d)
    (hlarge : (d-1) * 2^(2*(d*(d-1))+3) < p) (hw : SplitFactor p d W)
    (k : ℕ) (hk : k ≤ 2*(d*(d-1))+3) :
    (∑ a ∈ Ico 1 p, shiftMass p k (fun t => W t ^ a)) ≤
      (((d-1) * 2^(2*(d*(d-1))+3) : ℕ) : ℝ) * (p : ℝ)^k * (p : ℝ) ^ (1.5 : ℝ) := by
  rw [mul_comm _ ((p : ℝ)^k), mul_assoc]
  apply shiftMass_average (by positivity)
  intro vs hlen hvs
  have hle : (d-1) * 2^vs.length ≤ (d-1) * 2^(2*(d*(d-1))+3) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hlen.le.trans hk))
  exact (scalar_split_first_moment hp hd hw vs hvs (hle.trans_lt hlarge)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity))

end PrimeFactors
