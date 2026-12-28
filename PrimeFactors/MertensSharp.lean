import PrimeFactors.CubeTotal
import PrimeFactors.Cube
import PrimeFactors.ReverseSum

/-! The weighted estimate in §4 with a bounded remainder, followed by
an unweighted Mertens formula. All constants may depend on the field. -/
noncomputable section
namespace PrimeFactors
open NumberField Ideal Real Finset Filter Topology
open scoped Classical

theorem degreePrimeSum_bounded (K : Type) [Field K] [NumberField K] :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ y : ℝ in atTop, |degreePrimeSum K y - log y| ≤ A := by
  let d := Module.finrank ℚ K
  have hd : 1 ≤ d := Module.finrank_pos
  obtain ⟨C,hC,D,hD,hs⟩ := norm_cube K
  obtain ⟨A,_,ha⟩ := cube_prime_sum d hd hC
  obtain ⟨B,_,hb⟩ := log_square_sum_bound
  have hc := zero_lt_one.trans_le hC
  have hd' := zero_lt_one.trans_le hD
  let M := 1 + D * C
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hm := zero_lt_one.trans_le hM
  refine dyadic_interpolate (degreePrimeSum_mono K) hd hC
    ⟨d * (D * A + B * (3 * M)) + log C, ?_⟩
  intro k
  let T := (2 : ℝ)^k
  let X := C * T^d
  let e := fun p : ℕ => D / T * (p : ℝ) ^ ((1 : ℝ) / d - 1)
  have ht : 0 < T := by unfold T; positivity
  have hx : 0 < X := by unfold X; positivity
  obtain ⟨s,hcard,hsize,hw⟩ := hs (2^k) (one_le_pow₀ (by decide))
  push_cast at hsize hw
  have hcard' : (s.card : ℝ) = T ^ d := by rw [hcard]; push_cast; rfl
  have h₁ := cube_log_bound (pow_pos ht d) hC hcard' hsize
  have h₂ := cube_prime_total (e := e) (pow_pos ht d) hx hM hsize
    (cube_mass_bound hd ht hC hD hsize hw) (fun p => by unfold e; positivity) hw
  have h₃ : (∑ p ∈ primeThrough X, log p * e p) ≤ D * A := by
    calc
      _ = D / T * ∑ p ∈ primeThrough X, log p * (p : ℝ) ^ ((1 : ℝ) / d - 1) := by
          rw [mul_sum]
          exact sum_congr rfl fun p _ => by unfold e; ring
      _ ≤ D / T * (A * T) := mul_le_mul_of_nonneg_left (ha k) (by positivity)
      _ = _ := by field_simp
  have h₄ := hb (primeThrough X) fun p hp => ((mem_primeThrough hx.le).mp hp).1.pos
  refine (abs_sub_le (degreePrimeSum K X) (cubeLog s (T ^ d)) (log X)).trans ?_
  rw [abs_sub_comm (degreePrimeSum K X)]
  exact add_le_add (h₂.trans (mul_le_mul_of_nonneg_left
    (add_le_add h₃ (mul_le_mul_of_nonneg_right h₄ (by positivity))) (Nat.cast_nonneg _))) h₁

theorem weighted_prime_roots {F : Polynomial ℤ}
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ y : ℝ in atTop,
      |(∑ p ∈ primeThrough y, rootWeight F p * log p) - log y| ≤ A := by
  obtain ⟨K,_,_,hK⟩ := exists_degreeOne hirr
  obtain ⟨N,hN⟩ := eventually_atTop.1 hK
  obtain ⟨A,hA,ha⟩ := degreePrimeSum_bounded K
  let g := fun p : ℕ => rootWeight F p * log p - ((degreeOne K p : ℝ) / p) * log p
  let E := ∑ p ∈ primeThrough N, g p
  refine ⟨|E|+A, by positivity, ?_⟩
  filter_upwards [ha,eventually_ge_atTop (N : ℝ)] with X hX hx
  have hx0 := (Nat.cast_nonneg N).trans hx
  have hsub : primeThrough N ⊆ primeThrough X := fun p hp => by
    obtain ⟨hpr,hp'⟩ := (mem_primeThrough (Nat.cast_nonneg N)).mp hp
    exact (mem_primeThrough hx0).mpr ⟨hpr,hp'.trans hx⟩
  have heq : E = ∑ p ∈ primeThrough X, g p := by
    apply sum_subset hsub
    intro p hp hn
    have hpr := ((mem_primeThrough hx0).mp hp).1
    have hnp : N ≤ p := le_of_not_gt fun hlt => hn ((mem_primeThrough
      (Nat.cast_nonneg N)).mpr ⟨hpr, Nat.cast_le.mpr hlt.le⟩)
    simp [g,rootWeight,hN _ hnp hpr]
  refine (abs_sub_le _ (degreePrimeSum K X) (log X)).trans (add_le_add ?_ hX)
  rw [heq]
  simp only [g, degreePrimeSum, sum_sub_distrib, le_refl]

theorem unweighted_prime_roots {F : Polynomial ℤ}
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    ∃ b D : ℝ, 0 < D ∧ ∀ᶠ y : ℝ in atTop,
      |(∑ p ∈ primeThrough y, rootWeight F p) - log (log y) - b| ≤ D / log y :=
  prime_root_remainder (weighted_prime_roots hirr)

end PrimeFactors
