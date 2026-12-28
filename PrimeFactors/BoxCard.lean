import PrimeFactors.Scales

/-!
# Number of samples in an occupied rectangle

Each tuple is counted with its actual number of roots. Large prime
factors ensure the leading coefficient survives reduction. The two
integer coordinates are p and the product Q, which recovers its
unordered set of prime factors.
-/

noncomputable section
namespace PrimeFactors
open Finset Real Filter Topology

/-- Every prime factor of a tuple modulus exceeds the threshold needed
to bound its contribution by d. -/
theorem rho_tuple_le {F : Polynomial ℤ} {d : ℕ} {X : ℝ} {a : ℕ × Finset ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hx : 1 < X)
    (hlarge : (F.leadingCoeff.natAbs : ℝ) < X ^ lowerExp d) (ha : a ∈ tuples d X) :
    rho F (modulus a) ≤ d ^ (width d + 1) := by
  have hF : F ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hdeg
    omega
  obtain ⟨⟨hp, hlo, _⟩, hs, hc⟩ := mem_tuples.mp ha
  obtain ⟨_, hmid, hgap, _⟩ := range_bounds hd hx
  have hnot : a.1 ∉ a.2 := fun h => not_lt_of_ge (hgap.trans hlo) (hs _ h).2.2
  have hprime : ∀ q ∈ insert a.1 a.2, q.Prime := by
    intro q hq
    rcases mem_insert.mp hq with rfl | h
    · exact hp
    · exact (hs q h).1
  have hmin : ∀ q ∈ insert a.1 a.2, F.leadingCoeff.natAbs < q := by
    intro q hq
    apply Nat.cast_lt (α := ℝ) |>.mp
    apply hlarge.trans_le
    rcases mem_insert.mp hq with rfl | h
    · exact hmid.trans (hgap.trans hlo)
    · exact (hs q h).2.1
  have h := rho_prod_le hF (insert a.1 a.2) hprime hmin
  rw [prod_insert hnot, card_insert_of_notMem hnot, hc, hdeg] at h
  exact h

/-- Clipping either lower endpoint to the allowed prime range preserves
the upper bounds on the two coordinates. -/
theorem block_coordinate_bounds {F : Polynomial ℤ} {d : ℕ} {X : ℝ}
    {b : ℕ × ℕ} {i : Sample} (hd : 2 ≤ d) (hx : 1 < X) (hl : 3 ≤ log X)
    (hi : i ∈ block (samples F d X) X b) :
    pCoord i < 2 * boxB d X b ^ d ∧ qCoord i < 2 * boxY d X b := by
  obtain ⟨hs, rfl⟩ := mem_filter.mp hi
  obtain ⟨hp, hQ⟩ := tuple_bounds hd hx (mem_sample_tuple hs)
  have hr := zero_lt_one.trans (binRatio_gt_one hl)
  have hx0 := zero_lt_one.trans hx
  have hr2 : binRatio X ≤ 2 := by
    unfold binRatio
    have : 1 / log X ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  constructor
  · rw [boxB, rpow_inv_natCast_pow (by positivity) (by omega)]
    refine (bucket_mem hl hp.1).2.trans_le ?_
    exact mul_le_mul hr2 (le_max_left _ _) (pow_pos hr _).le (by norm_num)
  · refine (bucket_mem hl hQ.1).2.trans_le ?_
    exact mul_le_mul hr2 (le_max_left _ _) (pow_pos hr _).le (by norm_num)

private def coordinates (a : ℕ × Finset ℕ) : ℕ × ℕ := (a.1, ∏ p ∈ a.2, p)

/-- The p and Q coordinates recover the prime tuple uniquely. -/
private lemma coordinates_inj {d : ℕ} {X : ℝ} {t : Finset (ℕ × Finset ℕ)}
    (ht : t ⊆ tuples d X) : Set.InjOn coordinates t := by
  have recover (a : ℕ × Finset ℕ) (ha : a ∈ t) :
      (coordinates a).2.primeFactors = a.2 :=
    Nat.primeFactors_prod (fun q h => ((mem_tuples.mp (ht ha)).2.1 q h).1)
  intro a ha b hb he
  exact Prod.ext (congrArg (fun z : ℕ × ℕ => z.1) he)
    ((recover a ha).symm.trans ((congrArg (fun z : ℕ × ℕ => z.2.primeFactors) he).trans
      (recover b hb)))

private lemma tuple_card_bound {d : ℕ} {X B Y : ℝ} {t : Finset (ℕ × Finset ℕ)}
    (ht : t ⊆ tuples d X) (hB : 0 ≤ B) (hY : 0 ≤ Y)
    (hsize : ∀ a ∈ t, (a.1 : ℝ) < 2 * B ^ d ∧ ((∏ p ∈ a.2, p : ℕ) : ℝ) < 2 * Y) :
    (t.card : ℝ) ≤ 4 * B ^ d * Y := by
  have hcard : t.card ≤ (Ioc 0 ⌊2 * B ^ d⌋₊ ×ˢ Ioc 0 ⌊2 * Y⌋₊).card := by
    refine card_le_card_of_injOn coordinates ?_ (coordinates_inj ht)
    intro a ha
    obtain ⟨hlo, hhi⟩ := hsize a ha
    obtain ⟨⟨hp, _⟩, hs, _⟩ := mem_tuples.mp (ht ha)
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨hp.pos,
      (Nat.le_floor_iff (by positivity)).mpr hlo.le⟩, mem_Ioc.mpr
      ⟨prod_pos (fun q h => (hs q h).1.pos), (Nat.le_floor_iff (by positivity)).mpr hhi.le⟩⟩
  rw [card_product, Nat.card_Ioc, Nat.card_Ioc, Nat.sub_zero, Nat.sub_zero] at hcard
  refine (Nat.cast_le (α := ℝ) |>.mpr hcard).trans ?_
  rw [Nat.cast_mul]
  calc
    _ ≤ (2 * B ^ d) * (2 * Y) := mul_le_mul (Nat.floor_le (by positivity))
      (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

/-- Explicit uniform count. The constant is four times the largest
possible number of roots for one tuple with good reduction. -/
theorem box_card_bound {F : Polynomial ℤ} {d : ℕ} {X : ℝ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hx : 1 < X) (hl : 3 ≤ log X)
    (hlarge : (F.leadingCoeff.natAbs : ℝ) < X ^ lowerExp d) (b : ℕ × ℕ) :
    ((block (samples F d X) X b).card : ℝ) ≤
      (4 * (d : ℝ) ^ (width d + 1)) * boxB d X b ^ d * boxY d X b := by
  let s := block (samples F d X) X b
  let t := s.image Sigma.fst
  have ht : t ⊆ tuples d X := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact mem_sample_tuple (F := F) (i := i) (mem_filter.mp hi).1
  have hsize : ∀ a ∈ t, (a.1 : ℝ) < 2 * boxB d X b ^ d ∧
      ((∏ p ∈ a.2, p : ℕ) : ℝ) < 2 * boxY d X b := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact block_coordinate_bounds hd hx hl hi
  have hY : 0 ≤ boxY d X b := by
    have hr := zero_lt_one.trans (binRatio_gt_one hl)
    exact (pow_pos hr b.2).le.trans (le_max_left _ _)
  have htuple := tuple_card_bound ht (zero_le_one.trans (boxB_ge_one hd hx b)) hY hsize
  have hs : s ⊆ t.sigma (fun a => rootResidues F (modulus a)) := by
    intro i hi
    exact mem_sigma.mpr ⟨mem_image_of_mem Sigma.fst hi, (mem_sigma.mp (mem_filter.mp hi).1).2⟩
  have hcount : s.card ≤ t.card * d ^ (width d + 1) := by
    refine (card_le_card hs).trans ?_
    rw [card_sigma, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun a ha => ?_
    exact rho_tuple_le hd hdeg hx hlarge (ht ha)
  calc
    _ ≤ ((t.card * d ^ (width d + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hcount
    _ = (t.card : ℝ) * (d : ℝ) ^ (width d + 1) := by rw [Nat.cast_mul, Nat.cast_pow]
    _ ≤ 4 * boxB d X b ^ d * boxY d X b * (d : ℝ) ^ (width d + 1) :=
      mul_le_mul_of_nonneg_right htuple (by positivity)
    _ = _ := by ring

theorem box_card_estimate {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d) (hdeg : F.natDegree = d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ b ∈ boxes (samples F d X) X,
      ((block (samples F d X) X b).card : ℝ) ≤ C * boxB d X b ^ d * boxY d X b := by
  have hd' : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hδ := delta_pos d
  have hscale := scale_pos_cast d
  have hlow : 0 < lowerExp d := by unfold lowerExp; positivity
  refine ⟨4 * (d : ℝ) ^ (width d + 1),
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd'), ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop 3,
    (tendsto_rpow_atTop hlow).eventually (eventually_gt_atTop (F.leadingCoeff.natAbs : ℝ))]
    with X hx hl hlarge
  exact fun b _ => box_card_bound hd hdeg hx hl hlarge b

end PrimeFactors
end
