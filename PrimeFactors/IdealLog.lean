import PrimeFactors.IdealBase

/-!
# Exact logarithmic convolution for integral ideals

We factor each nonzero ideal of norm at most X. A prime ideal P contributes
one log N(P) for each positive k with P^k dividing the ideal. Multiplication
by P^k then counts these multiples by a smaller ideal norm cutoff.
-/

noncomputable section
namespace PrimeFactors
open NumberField Ideal Finset UniqueFactorizationMonoid
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem over_iff_under {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)} :
    P ∈ overPrime K p ↔ Prime P ∧ Ideal.span {(p : ℤ)} = Ideal.under ℤ P := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h0 : Ideal.span {(p : ℤ)} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr hp.ne_zero)
  rw [overPrime, ← mem_coe, coe_primesOverFinset h0]
  change P.IsPrime ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ↔ _
  rw [Ideal.liesOver_iff]
  constructor
  · rintro ⟨hP, h⟩
    refine ⟨Ideal.prime_of_isPrime ?_ hP, h⟩
    intro hz
    rw [hz, Ideal.under_bot] at h
    exact h0 h
  · exact fun h => ⟨Ideal.isPrime_of_prime h.1, h.2⟩

/-- The sets of prime ideals over distinct rational primes are disjoint. -/
theorem over_disjoint (K : Type) [Field K] [NumberField K] {X : ℝ} (hx : 0 ≤ X) :
    (↑(primeThrough X) : Set ℕ).PairwiseDisjoint (overPrime K) := by
  intro p hp q hq hne
  apply Finset.disjoint_left.mpr
  intro P hP hQ
  have h1 := ((over_iff_under ((mem_primeThrough hx).mp hp).1).mp hP).2
  have h2 := ((over_iff_under ((mem_primeThrough hx).mp hq).1).mp hQ).2
  have he := h1.trans h2.symm
  apply hne
  apply Nat.dvd_antisymm
  · rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton, he, Ideal.mem_span_singleton]
  · rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton, ← he, Ideal.mem_span_singleton]

private theorem factors_subset_over {I : Ideal (𝓞 K)} {X : ℝ} (hx : 0 ≤ X)
    (hI : I ∈ idealBox K X) :
    (normalizedFactors I).toFinset ⊆ (primeThrough X).biUnion (overPrime K) := by
  obtain ⟨hI0, hIX⟩ := mem_idealBox.mp hI
  intro P hP
  have hmem := Multiset.mem_toFinset.mp hP
  have hpr := prime_of_normalized_factor P hmem
  haveI : P.IsPrime := Ideal.isPrime_of_prime hpr
  haveI : NeZero P := ⟨hpr.ne_zero⟩
  let p := absNorm (Ideal.under ℤ P)
  have hp : p.Prime := Nat.absNorm_under_prime P
  have hd : p ∣ absNorm I :=
    (Int.absNorm_under_dvd_absNorm P).trans (map_dvd absNorm (dvd_of_mem_normalizedFactors hmem))
  have hpos : 0 < absNorm I := Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.mp hI0)
  exact mem_biUnion.mpr ⟨p, (mem_primeThrough hx).mpr
    ⟨hp, (Nat.cast_le.mpr (Nat.le_of_dvd hpos hd)).trans hIX⟩,
    (over_iff_under hp).mpr ⟨hpr, Int.ideal_span_absNorm_eq_self _⟩⟩

/-- Number of nonzero ideals of norm at most X divisible by a fixed nonzero ideal. -/
theorem ideal_multiples_card (X : ℝ) {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) :
    (((idealBox K X).filter fun I => J ∣ I).card : ℝ) =
      idealA K (X / (absNorm J : ℝ)) := by
  have hj : 0 < (absNorm J : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.mp hJ))
  have he (I : Ideal (𝓞 K)) :
      I ∈ idealBox K (X / (absNorm J : ℝ)) ↔ J * I ∈ idealBox K X := by
    rw [mem_idealBox, mem_idealBox, le_div_iff₀ hj, map_mul, Nat.cast_mul,
      mul_comm (absNorm I : ℝ)]
    simp only [← Ideal.zero_eq_bot, mul_ne_zero_iff]
    exact ⟨fun h => ⟨⟨hJ, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  unfold idealA
  symm
  apply congrArg Nat.cast
  refine card_bij (fun I _ => J * I) ?_ ?_ ?_
  · exact fun I hI => mem_filter.mpr ⟨(he I).mp hI, dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => mul_left_cancel₀ hJ h
  · intro I hI
    obtain ⟨hI, A, rfl⟩ := mem_filter.mp hI
    exact ⟨A, (he A).mpr hI, rfl⟩

private theorem ideal_pow_dvd_count {I P : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hP : Prime P) (k : ℕ) :
    P ^ k ∣ I ↔ k ≤ (normalizedFactors I).count P := by
  rw [pow_dvd_iff_le_emultiplicity,
    emultiplicity_eq_count_normalizedFactors hP.irreducible hI, normalize_eq P]
  exact_mod_cast Iff.rfl

private theorem ideal_count_le {I P : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hP : Prime P) :
    (normalizedFactors I).count P ≤ absNorm I := by
  have h0 : 0 < absNorm I := Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.mp hI)
  have hz : absNorm P ≠ 0 := mt absNorm_eq_zero_iff.mp hP.ne_zero
  have ho : absNorm P ≠ 1 := mt absNorm_eq_one_iff.mp (Ideal.isPrime_of_prime hP).ne_top
  have h2 : 2 ≤ absNorm P := by omega
  have hd := map_dvd absNorm ((ideal_pow_dvd_count hI hP _).mpr le_rfl)
  rw [map_pow] at hd
  exact Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left h2 _).trans (Nat.le_of_dvd h0 hd))

/-- For a fixed I, expand the logarithm of its norm using the multiplicities
of all prime ideals dividing I. The cutoff L also covers the exponent at 2. -/
theorem log_ideal_powers {I : Ideal (𝓞 K)} {X : ℝ} {L : ℕ}
    (hx : 0 ≤ X) (hL : X ≤ (L : ℝ)) (hI : I ∈ idealBox K X) :
    Real.log (absNorm I) =
      ∑ P ∈ (primeThrough X).biUnion (overPrime K),
        ∑ k ∈ Icc 1 L, if P ^ k ∣ I then Real.log (absNorm P) else 0 := by
  let U := (primeThrough X).biUnion (overPrime K)
  have hp (P : Ideal (𝓞 K)) (hP : P ∈ U) : Prime P := by
    obtain ⟨p, hp, hmem⟩ := mem_biUnion.mp hP
    exact ((over_iff_under ((mem_primeThrough hx).mp hp).1).mp hmem).1
  have hsub := factors_subset_over hx hI
  obtain ⟨hi, hiX⟩ := mem_idealBox.mp hI
  have hIL : absNorm I ≤ L := Nat.cast_le.mp (hiX.trans hL)
  have hprod : I = ∏ P ∈ U, P ^ (normalizedFactors I).count P :=
    (prod_normalizedFactors_eq_self hi).symm.trans
      (prod_multiset_count_of_subset (normalizedFactors I) U hsub)
  have hnorm := congrArg (fun J : Ideal (𝓞 K) => Real.log (absNorm J)) hprod
  simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow] at hnorm
  refine hnorm.trans ?_
  rw [Real.log_prod]
  · refine sum_congr rfl fun P hP => ?_
    have hprime := hp P hP
    have hbound := (ideal_count_le hi hprime).trans hIL
    have he : (Icc 1 L).filter (fun k => P ^ k ∣ I) =
        Icc 1 ((normalizedFactors I).count P) := by
      ext k
      simp only [mem_filter, mem_Icc, ideal_pow_dvd_count hi hprime]
      omega
    rw [Real.log_pow, ← sum_filter, he, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  · intro P hP
    apply pow_ne_zero
    exact Nat.cast_ne_zero.mpr (mt absNorm_eq_zero_iff.mp (hp P hP).ne_zero)

/-- The exact prime-power convolution for the sum of log N(I) over
nonzero ideals I with N(I) ≤ X. The prime and norm cutoffs are inclusive. -/
theorem ideal_log_convolution (K : Type) [Field K] [NumberField K] {X : ℝ} (hx : 1 ≤ X)
    {L : ℕ} (hL : X ≤ (L : ℝ)) :
    (∑ I ∈ idealBox K X, Real.log (Ideal.absNorm I)) =
      ∑ p ∈ primeThrough X, ∑ P ∈ overPrime K p, ∑ k ∈ Finset.Icc 1 L,
        Real.log (Ideal.absNorm P) * idealA K (X / (Ideal.absNorm P : ℝ)^k) := by
  have hx0 := zero_le_one.trans hx
  rw [sum_congr rfl (fun I hI => log_ideal_powers hx0 hL hI), sum_comm,
    sum_biUnion (over_disjoint K hx0)]
  refine sum_congr rfl fun p hp => sum_congr rfl fun P hP => ?_
  have hpr := ((over_iff_under ((mem_primeThrough hx0).mp hp).1).mp hP).1
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have hcard := ideal_multiples_card X (J := P ^ k) (pow_ne_zero k hpr.ne_zero)
  rw [map_pow, Nat.cast_pow] at hcard
  rw [← sum_filter, sum_const, nsmul_eq_mul, hcard, mul_comm]

end PrimeFactors
end
