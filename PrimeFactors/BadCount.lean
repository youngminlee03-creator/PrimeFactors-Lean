import PrimeFactors.BoxCard
import PrimeFactors.BoxFloor

/-!
# Discarded samples in Lemma 3.2

For a fixed pair (p,rₚ) the integer b = aD is independent of Q.  Only a
bounded number of its prime divisors can occur in the two prime ranges.
For p dividing b we instead fix b first, using its dependence on the
d−1 short coordinates alone.
-/

noncomputable section
namespace PrimeFactors
open Real Finset Filter

/-- Large prime divisors of the exceptional integer. -/
def largeFactors (B : ℝ) (z : ℤ) : Finset ℕ :=
  z.natAbs.primeFactors.filter fun q => B ^ (0.48 : ℝ) ≤ (q : ℝ)

/-- Once B dominates the fixed coefficient bound, multiplying the distinct
large divisors proves a uniform bound on their number. -/
theorem largeFactors_card {B C : ℝ} {z : ℤ} {d : ℕ} (hB : 1 < B) (hC : C ≤ B)
    (hz : z ≠ 0) (hu : |(z : ℝ)| ≤ C * B ^ (((width d : ℝ) - 2) / 2)) :
    ((largeFactors B z).card : ℝ) ≤ 2 * (width d : ℝ) := by
  have hb := zero_lt_one.trans hB
  let P := largeFactors B z
  have hdvd : (∏ q ∈ P, q) ∣ z.natAbs :=
    (prod_dvd_prod_of_subset P z.natAbs.primeFactors (fun q => q)
      (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd z.natAbs)
  have hpow : (B ^ (0.48 : ℝ)) ^ P.card ≤ B ^ ((width d : ℝ) / 2) := by
    calc
      _ = ∏ _q ∈ P, B ^ (0.48 : ℝ) := (prod_const _).symm
      _ ≤ ∏ q ∈ P, (q : ℝ) :=
        prod_le_prod (fun _ _ => by positivity) (fun _ h => (mem_filter.mp h).2)
      _ ≤ (z.natAbs : ℝ) := by
        rw [← Nat.cast_prod]
        exact Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hdvd)
      _ = |(z : ℝ)| := by rw [Int.cast_natAbs, Int.cast_abs]
      _ ≤ B * B ^ (((width d : ℝ) - 2) / 2) :=
        hu.trans (mul_le_mul_of_nonneg_right hC (by positivity))
      _ = _ := by
        rw [show (width d : ℝ) / 2 = 1 + ((width d : ℝ) - 2) / 2 by ring,
          Real.rpow_add hb, Real.rpow_one]
  rw [← rpow_mul_natCast hb.le, rpow_le_rpow_left_iff hB] at hpow
  change (P.card : ℝ) ≤ _
  linarith [Nat.cast_nonneg (α := ℝ) (width d)]

private theorem delta_le_small (d : ℕ) : delta d ≤ 1 / 80 := by
  have h : 1 ≤ (scale d : ℝ) := Nat.one_le_cast.mpr (scale_pos d)
  have hw : 1 ≤ (4 : ℝ) ^ width d := one_le_pow₀ (by norm_num)
  apply one_div_le_one_div_of_le (by norm_num)
  unfold denom
  nlinarith

/-- Upper bound on the scale of an occupied box. -/
theorem boxB_upper {F : Polynomial ℤ} {d : ℕ} {X : ℝ} {k : ℕ × ℕ}
    (hd : 2 ≤ d) (hx : 1 < X) (hl : 3 ≤ log X)
    (hk : k ∈ boxes (samples F d X) X) :
    boxB d X k ≤ X ^ (2 * upperExp d) := by
  obtain ⟨i, hmem, rfl⟩ := mem_image.mp hk
  have ht := mem_sample_tuple hmem
  have hp := (tuple_bounds hd hx ht).1.1
  obtain ⟨⟨_, hp₁, hp₂⟩, _⟩ := mem_tuples.mp ht
  have hx0 := zero_lt_one.trans hx
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : max (binRatio X ^ (cell X i).1) (X ^ (2 * d * lowerExp d)) ≤ pCoord i :=
    max_le (bucket_mem hl hp).1 hp₁
  have hm0 : 0 ≤ max (binRatio X ^ (cell X i).1) (X ^ (2 * d * lowerExp d)) :=
    le_trans (rpow_pos_of_pos hx0 _).le (le_max_right _ _)
  refine (rpow_le_rpow hm0 (hm.trans hp₂.le) (inv_nonneg.mpr hd0.le)).trans_eq ?_
  rw [← rpow_mul hx0.le]
  congr 1
  field_simp

/-- Each small prime of Q lies between the powers used in §3. -/
theorem block_prime_bounds {F : Polynomial ℤ} {d : ℕ} {X : ℝ} {k : ℕ × ℕ} {i : Sample}
    (hd : 2 ≤ d) (hx : 1 < X) (hl : 3 ≤ log X)
    (hi : i ∈ block (samples F d X) X k) {q : ℕ} (hq : q ∈ i.1.2) :
    boxB d X k ^ (0.48 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ boxB d X k ^ (0.52 : ℝ) := by
  have hmem := (mem_filter.mp hi).1
  have hk : k ∈ boxes (samples F d X) X :=
    mem_image.mpr ⟨i, hmem, (mem_filter.mp hi).2⟩
  have hU := boxB_upper hd hx hl hk
  obtain ⟨_, hlo, hhi⟩ := (mem_tuples.mp (mem_sample_tuple hmem)).2.1 q hq
  have hx0 := zero_lt_one.trans hx
  have hs := scale_pos_cast d
  have hδ := delta_le_small d
  constructor
  · refine (rpow_le_rpow (zero_le_one.trans (boxB_ge_one hd hx _)) hU
      (by norm_num : (0 : ℝ) ≤ 0.48)).trans (le_trans ?_ hlo)
    rw [← rpow_mul hx0.le]
    apply rpow_le_rpow_of_exponent_le hx.le
    unfold upperExp lowerExp
    field_simp
    linarith
  · refine hhi.le.trans (le_trans ?_ (rpow_le_rpow (by positivity)
      (boxB_floor hd hx _) (by norm_num : (0 : ℝ) ≤ 0.52)))
    rw [← rpow_mul hx0.le]
    apply rpow_le_rpow_of_exponent_le hx.le
    unfold upperExp lowerExp
    field_simp
    linarith

private theorem cover_count {α β : Type} {s : Finset α} {t : Finset β}
    {U M : ℝ} (P : α → β → Prop) (ht : (t.card : ℝ) ≤ U) (hM : 0 ≤ M)
    (hcover : ∀ a ∈ s, ∃ b ∈ t, P a b)
    (hbound : ∀ b ∈ t, ∀ a : Finset α, a ⊆ s → a.Nonempty →
      (∀ i ∈ a, P i b) → (a.card : ℝ) ≤ M) : (s.card : ℝ) ≤ U * M := by
  classical
  let T (b : β) := s.filter fun i => P i b
  have hs : s ⊆ t.biUnion T := by
    intro i hi
    obtain ⟨b, hb, hp⟩ := hcover i hi
    exact mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hi, hp⟩⟩
  calc
    _ ≤ ((∑ b ∈ t, (T b).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)
    _ ≤ ∑ _b ∈ t, M := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun b hb => ?_
      rcases (T b).eq_empty_or_nonempty with he | hne
      · simpa only [he, card_empty, Nat.cast_zero] using hM
      · exact hbound b hb (T b) (filter_subset _ _) hne (fun _ h => (mem_filter.mp h).2)
    _ = t.card * M := by rw [sum_const, nsmul_eq_mul]
    _ ≤ U * M := mul_le_mul_of_nonneg_right ht hM

private def positiveOptions (L : ℝ) : Finset ℕ := Ioc 0 ⌊L⌋₊

private theorem mem_positiveOptions {n : ℕ} {L : ℝ} (hn : 0 < n) (h : (n : ℝ) ≤ L) :
    n ∈ positiveOptions L :=
  mem_Ioc.mpr ⟨hn, (Nat.le_floor_iff ((Nat.cast_nonneg n).trans h)).mpr h⟩

private theorem positiveOptions_card {L : ℝ} (hL : 0 ≤ L) :
    ((positiveOptions L).card : ℝ) ≤ L := by
  rw [positiveOptions, Nat.card_Ioc, Nat.sub_zero]
  exact Nat.floor_le hL

/-- The integer b assigned to a pair (p,rₚ), viewed on the actual sample space. -/
def sampleParameter (b : ℕ → ℕ → ℤ) (i : Sample) : ℤ := b i.1.1 (i.2 % i.1.1)

private def sampleQ (i : Sample) : ℕ := ∏ q ∈ i.1.2, q

private theorem fixed_coordinates_count {F : Polynomial ℤ} {d : ℕ} {X : ℝ}
    {s : Finset Sample} {p Q : ℕ} (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hx : 1 < X)
    (hlarge : (F.leadingCoeff.natAbs : ℝ) < X ^ lowerExp d)
    (hs : s ⊆ samples F d X) (hne : s.Nonempty) (hp : ∀ i ∈ s, i.1.1 = p)
    (hQ : ∀ i ∈ s, sampleQ i = Q) : (s.card : ℝ) ≤ (d : ℝ) ^ (width d + 1) := by
  obtain ⟨j, hj⟩ := hne
  have he (i : Sample) (hi : i ∈ s) : i.1 = (p, Q.primeFactors) := by
    refine Prod.ext (hp i hi) ?_
    change i.1.2 = Q.primeFactors
    rw [← hQ i hi, sampleQ, Nat.primeFactors_prod
      (fun q h => ((mem_tuples.mp (mem_sample_tuple (hs hi))).2.1 q h).1)]
  have ht := mem_sample_tuple (hs hj)
  rw [he j hj] at ht
  have hcard : s.card ≤ (rootResidues F (modulus (p, Q.primeFactors))).card := by
    apply card_le_card_of_injOn Sigma.snd
    · intro i hi
      rw [← he i hi]
      exact (mem_sigma.mp (hs hi)).2
    · intro i hi j hj h
      exact Sigma.ext ((he i hi).trans (he j hj).symm) (heq_of_eq h)
  rw [card_rootResidues] at hcard
  exact_mod_cast hcard.trans (rho_tuple_le hd hdeg hx hlarge ht)

private theorem sampleQ_pos {F : Polynomial ℤ} {d : ℕ} {X : ℝ} {i : Sample}
    (hi : i ∈ samples F d X) : 0 < sampleQ i :=
  prod_pos fun q h => ((mem_tuples.mp (mem_sample_tuple hi)).2.1 q h).1.pos

private theorem factor_options_card {B C L : ℝ} {z : ℤ} {d : ℕ}
    (hB : 1 < B) (hC : C ≤ B) (hz : z ≠ 0)
    (hu : |(z : ℝ)| ≤ C * B ^ (((width d : ℝ) - 2) / 2)) (hL : 0 ≤ L) :
    (((largeFactors B z ×ˢ positiveOptions L).card : ℕ) : ℝ) ≤
      2 * (width d : ℝ) * L := by
  rw [card_product, Nat.cast_mul]
  exact mul_le_mul (largeFactors_card hB hC hz hu) (positiveOptions_card hL)
    (Nat.cast_nonneg _) (by positivity)

private theorem exceptionalQ_options {F : Polynomial ℤ} {d : ℕ} {X : ℝ} {k : ℕ × ℕ}
    {i : Sample} {z : ℤ} (hd : 2 ≤ d) (hx : 1 < X) (hl : 3 ≤ log X)
    (hi : i ∈ block (samples F d X) X k) (hz : z ≠ 0)
    (hbad : ¬ (sampleQ i).Coprime z.natAbs) :
    ∃ e ∈ largeFactors (boxB d X k) z ×ˢ
      positiveOptions (2 * boxY d X k / boxB d X k ^ (0.48 : ℝ)),
      sampleQ i = e.1 * e.2 := by
  obtain ⟨q, hp, hq, hdiv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hmem := (mem_filter.mp hi).1
  have hQ := sampleQ_pos hmem
  have hmq : q ∈ i.1.2 := by
    have hm := Nat.mem_primeFactors.mpr ⟨hp, hq, hQ.ne'⟩
    rw [sampleQ, Nat.primeFactors_prod
      (fun r h => ((mem_tuples.mp (mem_sample_tuple hmem)).2.1 r h).1)] at hm
    exact hm
  have hlo := (block_prime_bounds hd hx hl hi hmq).1
  have hB := zero_lt_one.trans_le (boxB_ge_one hd hx k)
  refine ⟨(q, sampleQ i / q), mem_product.mpr ⟨mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp, hdiv, (Int.natAbs_pos.mpr hz).ne'⟩, hlo⟩,
    mem_positiveOptions (Nat.div_pos (Nat.le_of_dvd hQ hq) hp.pos) ?_⟩,
    (Nat.mul_div_cancel' hq).symm⟩
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg _)).trans ?_
  rw [← Nat.cast_mul, Nat.mul_div_cancel' hq]
  exact (block_coordinate_bounds hd hx hl hi).2.le

/-- The hypotheses apply only to the samples being counted. There is no
restriction on the number of different parameters b in this case. -/
theorem badQ_count {F : Polynomial ℤ} {d : ℕ} {X C : ℝ} {k : ℕ × ℕ}
    {s : Finset Sample} (b : ℕ → ℕ → ℤ)
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hx : 1 < X) (hl : 3 ≤ log X)
    (hlarge : (F.leadingCoeff.natAbs : ℝ) < X ^ lowerExp d)
    (hB : 1 < boxB d X k) (hC : C ≤ boxB d X k)
    (hs : s ⊆ block (samples F d X) X k)
    (hb : ∀ i ∈ s, sampleParameter b i ≠ 0 ∧
      |(sampleParameter b i : ℝ)| ≤ C * boxB d X k ^ (((width d : ℝ) - 2) / 2))
    (hbad : ∀ i ∈ s, ¬ (∏ q ∈ i.1.2, q).Coprime (sampleParameter b i).natAbs) :
    (s.card : ℝ) ≤ (8 * (d : ℝ) * width d * d ^ (width d + 1)) *
      boxB d X k ^ ((d : ℝ) - 0.48) * boxY d X k := by
  let B := boxB d X k
  let Y := boxY d X k
  let M := (d : ℝ) ^ (width d + 1)
  let L := 2 * Y / B ^ (0.48 : ℝ)
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hY : 0 ≤ Y := le_trans (rpow_pos_of_pos (zero_lt_one.trans hx) _).le
    (le_max_right _ _)
  have hL : 0 ≤ L := by unfold L; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hmem (i : Sample) (hi : i ∈ s) := (mem_filter.mp (hs hi)).1
  have hF : F ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hdeg
    omega
  suffices (s.card : ℝ) ≤ (2 * B ^ d) * ((d : ℝ) * ((2 * width d * L) * M)) by
    refine this.trans_eq ?_
    change _ = 8 * (d : ℝ) * width d * M * B ^ ((d : ℝ) - 0.48) * Y
    rw [rpow_sub hB0, rpow_natCast]
    unfold L
    ring
  refine cover_count (fun i p => i.1.1 = p) (positiveOptions_card (by positivity))
    (by positivity) ?_ ?_
  · intro i hi
    exact ⟨i.1.1, mem_positiveOptions (mem_tuples.mp (mem_sample_tuple (hmem i hi))).1.1.pos
      (block_coordinate_bounds hd hx hl (hs hi)).1.le, rfl⟩
  intro p _ a ha hna hpa
  obtain ⟨j, hj⟩ := hna
  have htp := (mem_tuples.mp (mem_sample_tuple (hmem j (ha hj)))).1
  rw [hpa j hj] at htp
  have hroot : ((rootResidues F p).card : ℝ) ≤ d := by
    rw [card_rootResidues, ← hdeg]
    obtain ⟨_, hmid, hgap, _⟩ := range_bounds hd hx
    exact Nat.cast_le.mpr (rho_large_prime hF htp.1 (Nat.cast_lt (α := ℝ) |>.mp
      (hlarge.trans_le (hmid.trans (hgap.trans htp.2.1)))))
  refine cover_count (fun i r => i.2 % p = r) hroot (by positivity) ?_ ?_
  · intro i hi
    have hr : i.2 ∈ rootResidues F (modulus i.1) := (mem_sigma.mp (hmem i (ha hi))).2
    have hp : p ∣ modulus i.1 := by
      rw [← hpa i hi]
      exact dvd_mul_right _ _
    exact ⟨_, mem_rootResidues.mpr ⟨Nat.mod_lt _ htp.1.pos,
      root_reduce_mod hp (mem_rootResidues.mp hr).2⟩, rfl⟩
  intro r _ t ht hnt hrt
  have he (i : Sample) (hi : i ∈ t) : sampleParameter b i = b p r := by
    rw [sampleParameter, hpa i (ht hi), hrt i hi]
  obtain ⟨j, hj⟩ := hnt
  have hu := hb j (ha (ht hj))
  rw [he j hj] at hu
  refine cover_count (fun i e => sampleQ i = e.1 * e.2)
    (factor_options_card hB hC hu.1 hu.2 hL) hM ?_ ?_
  · intro i hi
    have hbad' := hbad i (ha (ht hi))
    rw [he i hi] at hbad'
    exact exceptionalQ_options hd hx hl (hs (ha (ht hi))) hu.1 hbad'
  intro e _ w hw hn he'
  exact fixed_coordinates_count hd hdeg hx hlarge (fun i h => hmem i (ha (ht (hw h))))
    hn (fun i h => hpa i (ht (hw h))) he'

/-- If p divides b, first fix b. Its large prime factors give all possible p.
The image bound is supplied below by the d−1 short coordinates. -/
theorem badP_count {F : Polynomial ℤ} {d : ℕ} {X C K : ℝ} {k : ℕ × ℕ}
    {s : Finset Sample} (b : ℕ → ℕ → ℤ)
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hx : 1 < X) (hl : 3 ≤ log X)
    (hlarge : (F.leadingCoeff.natAbs : ℝ) < X ^ lowerExp d)
    (hB : 1 < boxB d X k) (hC : C ≤ boxB d X k)
    (hs : s ⊆ block (samples F d X) X k)
    (hb : ∀ i ∈ s, sampleParameter b i ≠ 0 ∧
      |(sampleParameter b i : ℝ)| ≤ C * boxB d X k ^ (((width d : ℝ) - 2) / 2))
    (hK : ((s.image (sampleParameter b)).card : ℝ) ≤
      K * boxB d X k ^ ((d : ℝ) - 1))
    (hbad : ∀ i ∈ s, ¬ i.1.1.Coprime (sampleParameter b i).natAbs) :
    (s.card : ℝ) ≤ (4 * K * width d * (d : ℝ) ^ (width d + 1)) *
      boxB d X k ^ ((d : ℝ) - 1) * boxY d X k := by
  let B := boxB d X k
  let Y := boxY d X k
  let M := (d : ℝ) ^ (width d + 1)
  have hY : 0 ≤ Y := le_trans (rpow_pos_of_pos (zero_lt_one.trans hx) _).le
    (le_max_right _ _)
  have hM : 0 ≤ M := by unfold M; positivity
  have hmem (i : Sample) (hi : i ∈ s) := (mem_filter.mp (hs hi)).1
  suffices (s.card : ℝ) ≤ K * B ^ ((d : ℝ) - 1) * ((2 * width d * (2 * Y)) * M) by
    refine this.trans_eq ?_
    change _ = 4 * K * width d * M * B ^ ((d : ℝ) - 1) * Y
    ring
  refine cover_count (fun i z => sampleParameter b i = z) hK (by positivity)
    (fun i hi => ⟨_, mem_image_of_mem _ hi, rfl⟩) ?_
  intro z _ a ha hna hza
  obtain ⟨j, hj⟩ := hna
  have hu := hb j (ha hj)
  rw [hza j hj] at hu
  refine cover_count (fun i e => i.1.1 = e.1 ∧ sampleQ i = e.2)
    (factor_options_card hB hC hu.1 hu.2 (by positivity)) hM ?_ ?_
  · intro i hi
    have hup := (block_coordinate_bounds hd hx hl (hs (ha hi))).2.le
    have hp := (mem_tuples.mp (mem_sample_tuple (hmem i (ha hi)))).1.1
    have hdiv : i.1.1 ∣ z.natAbs := by
      rw [← hza i hi]
      exact not_not.mp (mt hp.coprime_iff_not_dvd.mpr (hbad i (ha hi)))
    have hlo : B ^ (0.48 : ℝ) ≤ (i.1.1 : ℝ) := by
      refine le_trans ?_ (sample_floor hd hx hl (hs (ha hi))).1
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le hB.le
        (by linarith [show 2 ≤ (d : ℝ) by exact_mod_cast hd])
    exact ⟨(i.1.1, sampleQ i), mem_product.mpr ⟨mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hdiv, (Int.natAbs_pos.mpr hu.1).ne'⟩, hlo⟩,
      mem_positiveOptions (sampleQ_pos (hmem i (ha hi))) hup⟩, rfl, rfl⟩
  intro e _ w hw hn he
  exact fixed_coordinates_count hd hdeg hx hlarge (fun i h => hmem i (ha (hw h)))
    hn (fun i h => (he i h).1) (fun i h => (he i h).2)

/-- Constant in the bound for discarded samples, where K bounds the number
of distinct values of aD divided by B^(d−1). -/
def discardCoeff (d : ℕ) (K : ℝ) : ℝ :=
  (4 * K + 8 * (d : ℝ)) * width d * (d : ℝ) ^ (width d + 1)

/-- The retained samples are exactly those coprime to b at both p and Q. -/
def retained (s : Finset Sample) (b : ℕ → ℕ → ℤ) : Finset Sample :=
  s.filter fun i => (modulus i.1).Coprime (sampleParameter b i).natAbs

theorem discarded_count {F : Polynomial ℤ} {d : ℕ} {X C K : ℝ} {k : ℕ × ℕ}
    {s : Finset Sample} (b : ℕ → ℕ → ℤ)
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hx : 1 < X) (hl : 3 ≤ log X)
    (hlarge : (F.leadingCoeff.natAbs : ℝ) < X ^ lowerExp d)
    (hB : 1 < boxB d X k) (hC : C ≤ boxB d X k) (hK0 : 0 ≤ K)
    (hs : s ⊆ block (samples F d X) X k)
    (hb : ∀ i ∈ s, sampleParameter b i ≠ 0 ∧
      |(sampleParameter b i : ℝ)| ≤ C * boxB d X k ^ (((width d : ℝ) - 2) / 2))
    (hK : ((s.image (sampleParameter b)).card : ℝ) ≤
      K * boxB d X k ^ ((d : ℝ) - 1)) :
    ((s \ retained s b).card : ℝ) ≤
      discardCoeff d K * boxB d X k ^ ((d : ℝ) - 0.48) * boxY d X k := by
  let P := s.filter fun i => ¬ i.1.1.Coprime (sampleParameter b i).natAbs
  let Q := s.filter fun i => ¬ (sampleQ i).Coprime (sampleParameter b i).natAbs
  have hP : P ⊆ s := filter_subset _ _
  have hQ : Q ⊆ s := filter_subset _ _
  have hunion : s \ retained s b ⊆ P ∪ Q := by
    intro i hi
    obtain ⟨hi, hbad⟩ := mem_sdiff.mp hi
    by_cases hp : i.1.1.Coprime (sampleParameter b i).natAbs
    · refine mem_union_right _ (mem_filter.mpr ⟨hi, fun hq => hbad ?_⟩)
      exact mem_filter.mpr ⟨hi, Nat.coprime_mul_iff_left.mpr ⟨hp, hq⟩⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hi, hp⟩)
  have hp := badP_count b hd hdeg hx hl hlarge hB hC (hP.trans hs)
    (fun i hi => hb i (hP hi))
    ((Nat.cast_le.mpr (card_le_card (image_mono _ hP))).trans hK)
    (fun _ h => (mem_filter.mp h).2)
  have hq := badQ_count b hd hdeg hx hl hlarge hB hC (hQ.trans hs)
    (fun i hi => hb i (hQ hi)) (fun _ h => (mem_filter.mp h).2)
  have hY : 0 ≤ boxY d X k := le_trans (rpow_pos_of_pos (zero_lt_one.trans hx) _).le
    (le_max_right _ _)
  have hp' := hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hB.le
      (show (d : ℝ) - 1 ≤ (d : ℝ) - 0.48 by linarith)) (by positivity)) hY)
  calc
    _ ≤ ((P.card + Q.card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hunion).trans (card_union_le _ _))
    _ = (P.card : ℝ) + Q.card := Nat.cast_add _ _
    _ ≤ _ := (add_le_add hp' hq).trans_eq (by unfold discardCoeff; ring)

/-- A parameter determined by n integer coordinates in [−2B,2B] has at most
(5B)^n values. The dependence only needs to hold on the given finite set. -/
theorem short_parameter_card {α β : Type} [DecidableEq β] {n : ℕ} {B : ℝ}
    {s : Finset α} (v : α → Fin n → ℤ) (f : α → β) (hB : 1 ≤ B)
    (hv : ∀ i ∈ s, ∀ j, |(v i j : ℝ)| ≤ 2 * B)
    (hf : ∀ i ∈ s, ∀ j ∈ s, v i = v j → f i = f j) :
    ((s.image f).card : ℝ) ≤ (5 * B) ^ n := by
  let A : Finset ℤ := Icc (-⌊2 * B⌋) ⌊2 * B⌋
  let V : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ => A)
  have hB0 := zero_lt_one.trans_le hB
  have hA : (A.card : ℝ) ≤ 5 * B := by
    have h0 : 0 ≤ ⌊2 * B⌋ := Int.floor_nonneg.mpr (by positivity)
    rw [show A = Icc (-⌊2 * B⌋) ⌊2 * B⌋ from rfl, Int.card_Icc,
      ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub,
      Int.cast_add, Int.cast_one, Int.cast_neg]
    linarith [Int.floor_le (2 * B)]
  have hV : (V.card : ℝ) ≤ (5 * B) ^ n := by
    rw [show V = Fintype.piFinset (δ := fun _ : Fin n => ℤ) (fun _ => A) from rfl,
      Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hA n
  have hm (i : α) (hi : i ∈ s) : v i ∈ V := by
    apply Fintype.mem_piFinset.mpr
    intro j
    have h : |v i j| ≤ ⌊2 * B⌋ := Int.le_floor.mpr (by rw [Int.cast_abs]; exact hv i hi j)
    exact mem_Icc.mpr (abs_le.mp h)
  refine le_trans (cover_count (fun y w => ∃ i ∈ s, f i = y ∧ v i = w)
    hV (by norm_num : (0 : ℝ) ≤ 1) ?_ ?_) (mul_one _).le
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact ⟨v i, hm i hi, i, hi, rfl, rfl⟩
  intro w _ T _ _ ht
  have h1 : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨i, hi, rfl, hu⟩ := ht x hx
    obtain ⟨j, hj, rfl, hu'⟩ := ht y hy
    exact hf i hi j hj (hu.trans hu'.symm)
  exact_mod_cast h1

/-- Specialization to the nonconstant part of the short polynomial. -/
theorem short_polynomial_parameter_card {α β : Type} [DecidableEq β] {d : ℕ} {B : ℝ}
    {s : Finset α} (P : α → Polynomial ℤ) (f : α → β) (hd : 2 ≤ d) (hB : 1 ≤ B)
    (hP : ∀ i ∈ s, (P i).natDegree < d ∧ ∀ j, |((P i).coeff j : ℝ)| ≤ 2 * B)
    (hf : ∀ i ∈ s, ∀ j ∈ s,
      P i - Polynomial.C ((P i).coeff 0) = P j - Polynomial.C ((P j).coeff 0) → f i = f j) :
    ((s.image f).card : ℝ) ≤ (5 : ℝ) ^ (d - 1) * B ^ ((d : ℝ) - 1) := by
  let v (i : α) (j : Fin (d - 1)) := (P i).coeff (j.val + 1)
  have he (i : α) (hi : i ∈ s) (j : α) (hj : j ∈ s) (h : v i = v j) : f i = f j := by
    apply hf i hi j hj
    ext n
    cases n with
    | zero => simp
    | succ n =>
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C, Nat.succ_ne_zero,
        if_false, sub_zero]
      by_cases hn : n + 1 < d
      · exact congrFun h ⟨n, by omega⟩
      · have hi' := (hP i hi).1
        have hj' := (hP j hj).1
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show (P i).natDegree < n + 1 by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (show (P j).natDegree < n + 1 by omega)]
  refine (short_parameter_card v f hB (fun i hi j => (hP i hi).2 _) he).trans_eq ?_
  rw [mul_pow, ← rpow_natCast B, Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]

/-- Uniform form of the discarded-sample estimate in Lemma 3.2. The choices
of b and of the short polynomial may be made separately for each box. -/
theorem eventually_discarded_count {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d)
    (hdeg : F.natDegree = d) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ k : ℕ × ℕ, ∀ b : ℕ → ℕ → ℤ, ∀ P : Sample → Polynomial ℤ,
      let s := block (samples F d X) X k
      let B := boxB d X k
      (∀ i ∈ s, sampleParameter b i ≠ 0 ∧
        |(sampleParameter b i : ℝ)| ≤ C * B ^ (((width d : ℝ) - 2) / 2)) →
      (∀ i ∈ s, (P i).natDegree < d ∧ ∀ j, |((P i).coeff j : ℝ)| ≤ 2 * B) →
      (∀ i ∈ s, ∀ j ∈ s, P i - Polynomial.C ((P i).coeff 0) =
        P j - Polynomial.C ((P j).coeff 0) → sampleParameter b i = sampleParameter b j) →
      ((s \ retained s b).card : ℝ) ≤
        discardCoeff d (5 ^ (d - 1)) * B ^ ((d : ℝ) - 0.48) * boxY d X k := by
  have hδ := delta_pos d
  have hsc := scale_pos_cast d
  have hL : 0 < lowerExp d := by unfold lowerExp; positivity
  have hL' : 0 < 2 * lowerExp d := by positivity
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop 3,
    (tendsto_rpow_atTop hL).eventually (eventually_gt_atTop (F.leadingCoeff.natAbs : ℝ)),
    (tendsto_rpow_atTop hL').eventually_ge_atTop C] with X hx hl hlarge hC
  intro k b P s B hb hP hf
  have hB := (one_lt_rpow hx hL').trans_le (boxB_floor hd hx k)
  exact discarded_count b hd hdeg hx hl hlarge hB (hC.trans (boxB_floor hd hx k))
    (by positivity) (Subset.refl s) hb
    (short_polynomial_parameter_card P (sampleParameter b) hd hB.le hP hf)

end PrimeFactors
