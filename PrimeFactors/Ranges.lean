import PrimeFactors.Constants
import PrimeFactors.Multiplicity
import Mathlib.Data.Finset.Prod

/-! Prime ranges and the admissible divisors from Proposition 2.1. -/

noncomputable section
namespace PrimeFactors

/-- Lower and upper exponents for the prime factors of Q. For p multiply by 2d. -/
def lowerExp (d : ℕ) : ℝ := (1 + delta d) / (scale d : ℝ)
def upperExp (d : ℕ) : ℝ := (1 + 2 * delta d) / (scale d : ℝ)

/-- The pair (p,Q) satisfies the prime ranges and pQ divides m.
A finite set of primes records the factors of Q without repetition or ordering. -/
def admissible (d : ℕ) (X : ℝ) (m : ℕ) (a : ℕ × ℕ) : Prop :=
  a.1 * a.2 ∣ m ∧ a.1.Prime ∧
  X ^ (2 * d * lowerExp d) ≤ (a.1 : ℝ) ∧ (a.1 : ℝ) < X ^ (2 * d * upperExp d) ∧
  ∃ s : Finset ℕ, s.card = width d ∧ (∏ q ∈ s, q) = a.2 ∧
    ∀ q ∈ s, q.Prime ∧ X ^ lowerExp d ≤ (q : ℝ) ∧ (q : ℝ) < X ^ upperExp d

def pairs (d : ℕ) (X : ℝ) (m : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (admissible d X m)

/-- The finite search bounds omit no admissible pair for a positive value of m. -/
theorem mem_pairs {d m : ℕ} {X : ℝ} {a : ℕ × ℕ} (hm : 0 < m) :
    a ∈ pairs d X m ↔ admissible d X m a := by
  classical
  rw [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · exact Nat.lt_succ_of_le (Nat.le_of_dvd hm ((dvd_mul_right _ _).trans h.1))
  · exact Nat.lt_succ_of_le (Nat.le_of_dvd hm ((dvd_mul_left _ _).trans h.1))

lemma range_bounds {d : ℕ} {X : ℝ} (hd : 2 ≤ d) (hX : 1 < X) :
    X ^ (1 / (scale d : ℝ)) < X ^ lowerExp d ∧
    X ^ lowerExp d ≤ X ^ upperExp d ∧
    X ^ upperExp d ≤ X ^ (2 * d * lowerExp d) ∧
    X ^ (2 * d * upperExp d) ≤ X := by
  have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hs := scale_pos_cast d
  have hδ := delta_pos d
  have ht : 4 * (d : ℝ) * delta d ≤ 1 := by
    rw [delta, ← mul_div_assoc, mul_one, div_le_iff₀ (denom_pos d), one_mul]
    have hs' : (d : ℝ) ≤ scale d := by
      exact_mod_cast (show d ≤ scale d by unfold scale; omega)
    have hp : 1 ≤ (4 : ℝ) ^ width d := one_le_pow₀ (by norm_num)
    unfold denom
    nlinarith
  have hw : (2 : ℝ) ≤ width d := by
    exact_mod_cast (show 2 ≤ width d by unfold width; omega)
  unfold lowerExp upperExp
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt hX ?_,
    Real.rpow_le_rpow_of_exponent_le hX.le ?_,
    Real.rpow_le_rpow_of_exponent_le hX.le ?_, ?_⟩
  · exact div_lt_div_of_pos_right (by linarith) hs
  · exact div_le_div_of_nonneg_right (by linarith) hs.le
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) hs.le
  · apply le_trans _ (Real.rpow_one X).le
    apply Real.rpow_le_rpow_of_exponent_le hX.le
    rw [← mul_div_assoc, div_le_iff₀ hs, one_mul]
    linarith [width_scale hd]

theorem pairs_card {d m : ℕ} {X : ℝ} (hd : 2 ≤ d) (hX : 1 < X) (hm : 0 < m)
    (hg : (m : ℝ) ≤ X ^ (d + 1)) : ((pairs d X m).card : ℝ) ≤ cap d := by
  obtain ⟨hlo, hmid, hgap, _⟩ := range_bounds hd hX
  suffices (pairs d X m).card ≤ 2 ^ (scale d * (d + 1)) by
    unfold cap
    exact_mod_cast this
  apply pair_multiplicity_bound _ m X (scale d) (d + 1) (scale_pos d) hX hm hg
  · intro a ha
    obtain ⟨_, hp, hl, _⟩ := (mem_pairs hm).mp ha
    exact ⟨hp, hlo.trans_le (hmid.trans (hgap.trans hl))⟩
  · intro a ha
    obtain ⟨_, _, hl, _, s, _, hprod, hq⟩ := (mem_pairs hm).mp ha
    refine ⟨s, hprod, fun q h => ?_⟩
    obtain ⟨hp, h1, h2⟩ := hq q h
    exact ⟨hp, hlo.trans_le h1, Nat.cast_lt.mp (h2.trans_le (hgap.trans hl))⟩
  · exact fun _ ha => ((mem_pairs hm).mp ha).1

/-- A witness for the lower bound on the small-prime logarithmic sum. -/
theorem pairs_support {d m : ℕ} {X : ℝ} (hd : 2 ≤ d) (hX : 1 < X) (hm : 0 < m)
    (ha : (pairs d X m).Nonempty) :
    ∃ s : Finset ℕ, s ⊆ m.primeFactors ∧ (∀ p ∈ s, (p : ℝ) ≤ X) ∧
      (1 + delta d) * Real.log X ≤ ∑ p ∈ s, Real.log p := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨hdiv, hp, hl, hu, s, hc, hprod, hq⟩ := (mem_pairs hm).mp ha
  obtain ⟨_, _, hgap, htop⟩ := range_bounds hd hX
  have hlt (q : ℕ) (h : q ∈ s) : (q : ℝ) < a.1 :=
    (hq q h).2.2.trans_le (hgap.trans hl)
  have hnot : a.1 ∉ s := fun h => lt_irrefl _ (hlt a.1 h)
  refine ⟨insert a.1 s, ?_, ?_, ?_⟩
  · intro p h
    apply Nat.mem_primeFactors.mpr
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨hp, (dvd_mul_right _ _).trans hdiv, hm.ne'⟩
    · have hdq : p ∣ (∏ q ∈ s, q) := Finset.dvd_prod_of_mem (fun q => q) h
      rw [hprod] at hdq
      exact ⟨(hq p h).1, hdq.trans ((dvd_mul_left _ _).trans hdiv), hm.ne'⟩
  · intro p h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hu.le.trans htop
    · exact (hlt p h).le.trans (hu.le.trans htop)
  · have hx := zero_lt_one.trans hX
    have hlog (r : ℝ) (q : ℕ) (h : X ^ r ≤ (q : ℝ)) : r * Real.log X ≤ Real.log q := by
      rw [← Real.log_rpow hx]
      exact Real.log_le_log (Real.rpow_pos_of_pos hx r) h
    have heq : (1 + delta d) * Real.log X =
        (2 * d * lowerExp d) * Real.log X + (width d : ℝ) * (lowerExp d * Real.log X) := by
      calc
        _ = ((width d : ℝ) + 2 * d) * lowerExp d * Real.log X := by
          rw [width_scale hd, lowerExp]
          have := scale_pos_cast d
          field_simp
        _ = _ := by ring
    rw [Finset.sum_insert hnot, heq]
    refine add_le_add (hlog _ _ hl) ?_
    rw [← hc, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun q h => hlog _ q (hq q h).2.1

end PrimeFactors
end
