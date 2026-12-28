import PrimeFactors.Rows
import PrimeFactors.BadCount
import PrimeFactors.CRTFactors

/-!
# Right-hand root indices for Lemma 3.2

The elements of each row are residue pairs (Q,r), with Q squarefree.
Partitioning them by the class of Q modulo aD counts each pair at most
once, even for a row whose parameter has not been used.
-/
noncomputable section
namespace PrimeFactors
open Finset Real

theorem right_root_data {F : Polynomial ℤ} {d : ℕ} {X : ℝ} {b : ℕ × ℕ} {i : RootPair}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hx : 1 < X) (hl : 3 ≤ Real.log X)
    (hlarge : (F.leadingCoeff.natAbs : ℝ) < X ^ lowerExp d)
    (hi : i ∈ (block (samples F d X) X b).image rightRoot) :
    Squarefree i.1 ∧ i.1.primeFactors.card = width d ∧
    (∀ q ∈ i.1.primeFactors, boxB d X b ^ (0.48 : ℝ) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ boxB d X b ^ (0.52 : ℝ)) ∧
    i.2 ∈ rootResidues F i.1 ∧ rho F i.1 ≤ d ^ width d := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  have hm := (mem_filter.mp hj).1
  obtain ⟨_, hq, hc⟩ := mem_tuples.mp (mem_sample_tuple hm)
  have hp (q : ℕ) (h : q ∈ j.1.2) := (hq q h).1
  have he : (rightRoot j).1.primeFactors = j.1.2 := Nat.primeFactors_prod hp
  have hF : F ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hdeg
    omega
  rw [he]
  refine ⟨?_, hc, fun q h => block_prime_bounds hd hx hl hj h,
    (sample_crt hd hx hm).2.2.2.2, ?_⟩
  · apply squarefree_prod_of_pairwise_isCoprime (s := j.1.2) (f := fun q => q)
    · intro q hq r hr hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp q hq) (hp r hr)).mpr hne)
    · exact fun q h => (hp q h).prime.squarefree
  · rw [← hc, ← hdeg]
    exact rho_prod_le hF j.1.2 hp fun q h =>
      Nat.cast_lt (α := ℝ) |>.mp (hlarge.trans_le (hq q h).2.1)

theorem right_fiber_count {F : Polynomial ℤ} {d : ℕ} {X : ℝ} {b : ℕ × ℕ}
    {s : Finset RootPair} (hd : 2 ≤ d) (hdeg : F.natDegree = d)
    (hx : 1 < X) (hl : 3 ≤ Real.log X)
    (hlarge : (F.leadingCoeff.natAbs : ℝ) < X ^ lowerExp d)
    (hs : s ⊆ (block (samples F d X) X b).image rightRoot) (Q : ℕ) :
    (s.filter (fun j => j.1 = Q)).card ≤ d ^ width d := by
  rcases (s.filter (fun j => j.1 = Q)).eq_empty_or_nonempty with he | ⟨i,hi⟩
  · rw [he, card_empty]
    exact Nat.zero_le _
  obtain ⟨him, rfl⟩ := mem_filter.mp hi
  have hr := (right_root_data hd hdeg hx hl hlarge (hs him)).2.2.2.2
  rw [← card_rootResidues] at hr
  refine le_trans (card_le_card_of_injOn Prod.snd ?_ ?_) hr
  · intro j hj
    obtain ⟨hj, he⟩ := mem_filter.mp hj
    rw [← he]
    exact (right_root_data hd hdeg hx hl hlarge (hs hj)).2.2.2.1
  · intro j hj k hk h
    exact Prod.ext ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm) h

/-- The cardinality bounds for the right indices, uniform in the assignment,
frequency, and row. -/
theorem rightSet_counts {F : Polynomial ℤ} {d : ℕ} {X : ℝ} {b : ℕ × ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hx : 1 < X) (hl : 3 ≤ Real.log X)
    (hlarge : (F.leadingCoeff.natAbs : ℝ) < X ^ lowerExp d)
    (a : Assignment) (h l : ℕ) :
    let R := a.makeRow (block (samples F d X) X b) h l
    (∑ c ∈ R.classes, ((R.indices c).card : ℝ)) ≤ 2 * (d : ℝ) ^ width d * boxY d X b ∧
    ∀ c ∈ R.classes, ∀ i ∈ R.indices c,
      (((R.indices c).filter (fun j => j.1 = i.1)).card : ℝ) ≤ (d : ℝ) ^ width d := by
  intro R
  let s := a.rightSet (block (samples F d X) X b) l
  have hs : s ⊆ (block (samples F d X) X b).image rightRoot := filter_subset _ _
  have hindices (c : ℕ) : R.indices c ⊆ s := filter_subset _ _
  refine ⟨?_, fun c _ i _ => ?_⟩
  · let T := Ioc 0 ⌊2 * boxY d X b⌋₊
    have hY : 0 ≤ boxY d X b := (rpow_pos_of_pos (zero_lt_one.trans hx) _).le.trans
      (le_max_right _ _)
    have hm (i : RootPair) (hi : i ∈ s) : i.1 ∈ T := by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp (hs hi)
      exact mem_Ioc.mpr ⟨(sample_crt hd hx (mem_filter.mp hj).1).2.1,
        (Nat.le_floor_iff (by positivity)).mpr (block_coordinate_bounds hd hx hl hj).2.le⟩
    have hcard : s.card ≤ T.card * d ^ width d := by
      have he := sum_card_fiberwise_eq_card_filter s T Prod.fst
      rw [filter_true_of_mem hm] at he
      rw [← he, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun q _ => right_fiber_count hd hdeg hx hl hlarge hs q
    have hsum : (∑ c ∈ R.classes, (R.indices c).card) ≤ s.card := by
      change (∑ c ∈ R.classes, (s.filter (fun i => i.1 % (a.row l).b = c)).card) ≤ _
      rw [sum_card_fiberwise_eq_card_filter s R.classes (fun i => i.1 % (a.row l).b)]
      exact card_filter_le _ _
    rw [← Nat.cast_sum]
    refine (Nat.cast_le.mpr (hsum.trans hcard)).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow, show T = Ioc 0 ⌊2 * boxY d X b⌋₊ from rfl, Nat.card_Ioc,
      Nat.sub_zero]
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans_eq
      (by ring)
  · exact_mod_cast right_fiber_count hd hdeg hx hl hlarge ((hindices c).trans hs) i.1

end PrimeFactors
