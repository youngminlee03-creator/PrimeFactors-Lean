import PrimeFactors.CubePrime

/-! Bounded remainder in the weighted Mertens formula. -/
noncomputable section
namespace PrimeFactors
open NumberField Ideal Real Finset Filter Topology
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

def degreePrimeSum (K : Type) [Field K] [NumberField K] (X : ℝ) :=
  ∑ p ∈ primeThrough X, ((degreeOne K p : ℝ) / p) * log p

theorem cube_prime_total {s : Finset (𝓞 K)} {Y X M : ℝ} {e : ℕ → ℝ}
    (hY : 0 < Y) (hx : 0 < X) (hM : 1 ≤ M)
    (hs : ∀ x ∈ s, Y ≤ (absNorm (Ideal.span {x}) : ℝ) ∧ (absNorm (Ideal.span {x}) : ℝ) ≤ X)
    (ha : ∀ J : Ideal (𝓞 K), J ≠ ⊥ → cubeMass s Y J ≤ M / (absNorm J : ℝ))
    (he : ∀ p, 0 ≤ e p)
    (hw : ∀ J : Ideal (𝓞 K), J ≠ ⊥ → (absNorm J : ℝ) ≤ X →
      |cubeMass s Y J - 1 / (absNorm J : ℝ)| ≤ e (absNorm J)) :
    |cubeLog s Y - degreePrimeSum K X| ≤
      (Module.finrank ℚ K : ℝ) * ((∑ p ∈ primeThrough X, log p * e p) +
        (∑ p ∈ primeThrough X, log p / (p:ℝ)^2) * (3*M)) := by
  let L := ⌈X⌉₊
  have hL : 1 ≤ L := Nat.ceil_pos.mpr hx
  have hmain : cubeLog s Y - degreePrimeSum K X =
      ∑ p ∈ primeThrough X, ∑ P ∈ overPrime K p, cubePrimeError (cubeMass s Y) L p P := by
    rw [cube_convolution hY hs hx.le (Nat.le_ceil X), degreePrimeSum, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [cubePrimeError, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
      degreeOne, inertiaAt, L]
    ring
  rw [hmain, sum_mul, ← sum_add_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  obtain ⟨hpr,hp'⟩ := (mem_primeThrough hx.le).mp hp
  have ht := log_natCast_nonneg p
  have ht' := he p
  have ht'' := zero_lt_one.trans_le hM
  refine (abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (total_inertia K hpr) (by positivity)))
  rw [sum_mul]
  refine sum_le_sum fun P hP => cube_prime_error hM ht'
    (fun J hJ => ⟨by unfold cubeMass; positivity, ha J hJ⟩) hL hpr hP ?_
  intro hf
  have heq := (overPrime_properties K hpr hP).2.1
  rw [hf, pow_one] at heq
  simpa only [heq] using hw P ((over_iff_under hpr).mp hP).1.ne_zero (by rwa [heq])

theorem degreePrimeSum_mono (K : Type) [Field K] [NumberField K] :
    MonotoneOn (degreePrimeSum K) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := zero_le_one.trans (Set.mem_Ici.mp hx)
  have hy0 : 0 ≤ y := hx0.trans hxy
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ =>
    mul_nonneg (by positivity) (log_natCast_nonneg _))
  intro p hp
  obtain ⟨hpr,hp'⟩ := (mem_primeThrough hx0).mp hp
  exact (mem_primeThrough hy0).mpr ⟨hpr,hp'.trans hxy⟩

end PrimeFactors
