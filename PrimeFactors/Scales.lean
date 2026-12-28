import PrimeFactors.Reduction

/-! Lemma 2.2 at the lower endpoints of the occupied rectangles.
Use the geometric grid from Partition, clipped to the prescribed ranges. -/
noncomputable section
namespace PrimeFactors
open Filter Topology Real Finset

def saving (d : ℕ) : ℝ := 4 * (scale d : ℝ) * delta d

def boxB (d : ℕ) (X : ℝ) (b : ℕ × ℕ) : ℝ :=
  (max (binRatio X ^ b.1) (X ^ (2 * d * lowerExp d))) ^ ((d : ℝ)⁻¹)

def boxY (d : ℕ) (X : ℝ) (b : ℕ × ℕ) : ℝ :=
  max (binRatio X ^ b.2) (X ^ ((width d : ℝ) * lowerExp d))

theorem saving_bounds (d : ℕ) : 0 < saving d ∧ saving d ≤ 1 / 4 := by
  have hs := scale_pos_cast d
  have hp : 1 ≤ (4 : ℝ) ^ width d := one_le_pow₀ (by norm_num)
  unfold saving
  refine ⟨mul_pos (by positivity) (delta_pos d), ?_⟩
  unfold delta denom
  field_simp
  linarith

theorem boxB_floor {d : ℕ} {X : ℝ} (hd : 2 ≤ d) (hx : 1 < X) (b : ℕ × ℕ) :
    X ^ (2 * lowerExp d) ≤ boxB d X b := by
  have hx0 := zero_lt_one.trans hx
  have hdp : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  refine le_trans ?_ (rpow_le_rpow (rpow_pos_of_pos hx0 _).le
    (le_max_right _ _) (inv_nonneg.mpr hdp.le))
  rw [← rpow_mul hx0.le, show 2 * (d : ℝ) * lowerExp d * (d : ℝ)⁻¹ =
    2 * lowerExp d by field_simp]

theorem boxB_ge_one {d : ℕ} {X : ℝ} (hd : 2 ≤ d) (hx : 1 < X) (b : ℕ × ℕ) :
    1 ≤ boxB d X b := by
  have hδ := delta_pos d
  refine le_trans (one_le_rpow hx.le ?_) (boxB_floor hd hx b)
  unfold lowerExp
  positivity

theorem box_scale {F : Polynomial ℤ} {d : ℕ} {X : ℝ} {b : ℕ × ℕ}
    (hd : 2 ≤ d) (hx : 1 < X) (hl : 3 ≤ log X)
    (hb : b ∈ boxes (samples F d X) X) :
    (boxB d X b)^d * boxY d X b ≤ X ^ (1 + 2 * delta d) := by
  have hx0 := zero_lt_one.trans hx
  have hr := zero_lt_one.trans (binRatio_gt_one hl)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  have ht := mem_sample_tuple hi
  obtain ⟨hp,hq⟩ := tuple_bounds hd hx ht
  obtain ⟨⟨_,hp',_⟩,hqs,hcard⟩ := mem_tuples.mp ht
  have hpB : boxB d X (cell X i) ^ d ≤ pCoord i := by
    rw [boxB,rpow_inv_natCast_pow (by positivity) (by omega)]
    exact max_le (bucket_mem hl hp.1).1 hp'
  have hqY : boxY d X (cell X i) ≤ qCoord i := by
    refine max_le (bucket_mem hl hq.1).1 ?_
    rw [mul_comm, rpow_mul_natCast hx0.le, ← hcard, ← prod_const, qCoord, Nat.cast_prod]
    exact prod_le_prod (fun _ _ => by positivity) (fun p h => (hqs p h).2.1)
  have hy : 0 ≤ boxY d X (cell X i) := by unfold boxY; positivity
  refine (mul_le_mul hpB hqY hy (Nat.cast_nonneg _)).trans ?_
  have h := (modulus_size hd hx ht).2.le
  rw [modulus,Nat.cast_mul] at h
  exact h

theorem frequency_room {d : ℕ} {X : ℝ} (hd : 2 ≤ d) (hx : 1 < X) (b : ℕ × ℕ) :
    X ^ (8 * delta d) ≤ boxB d X b ^ saving d := by
  have hx0 := zero_lt_one.trans hx
  have hs := scale_pos_cast d
  have hδ := delta_pos d
  refine le_trans ?_ (rpow_le_rpow (rpow_pos_of_pos hx0 _).le (boxB_floor hd hx b)
    (saving_bounds d).1.le)
  rw [← rpow_mul hx0.le]
  apply rpow_le_rpow_of_exponent_le hx.le
  unfold lowerExp saving
  field_simp
  nlinarith

def boxSum (F : Polynomial ℤ) (d : ℕ) (X : ℝ) (b : ℕ × ℕ) (h : ℕ) : ℂ :=
  ∑ i ∈ block (samples F d X) X b, phase (h * location i)

/-- Lemma 2.2 for the chosen half-open grid, with B and Y in the
notation of the manuscript. The same constant works in every box. -/
def Lemma22 (F : Polynomial ℤ) (d : ℕ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop, ∀ b ∈ boxes (samples F d X) X,
    ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ boxB d X b ^ saving d →
      ‖boxSum F d X b h‖ ≤ A * boxB d X b ^ ((d : ℝ) - saving d) * boxY d X b

theorem fourier_of_lemma22 {F : Polynomial ℤ} {d : ℕ} (hd : 2 ≤ d)
    (hf : Lemma22 F d) : FourierInput F d := by
  obtain ⟨A,hA,h⟩ := hf
  refine ⟨A,hA,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 3)] with X hbox hx hl
  intro b hb j hj hu
  have hB := zero_lt_one.trans_le (boxB_ge_one hd hx b)
  have hh := hbox b hb j hj (hu.trans (frequency_room hd hx b))
  refine hh.trans ?_
  rw [rpow_sub hB,rpow_natCast]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (fourier_saving hx (boxB_floor hd hx b) (box_scale hd hx hl hb)) hA.le)
  unfold saving
  ring

/-- Qualitative part of the estimate (FQ), with a closed prime cutoff. -/
def PrimeRootEstimate (F : Polynomial ℤ) : Prop :=
  ∃ c : ℝ, Tendsto (fun y : ℝ =>
    (∑ p ∈ primeThrough y, rootWeight F p) - log (log y)) atTop (𝓝 c)

theorem main_from_lemma22 {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hprime : PrimeRootEstimate F) (hf : Lemma22 F d) :
    PositiveProportion F d := by
  obtain ⟨_,hc⟩ := hprime
  exact main_of_fourier hd hdeg hirr (rootMean_of_closed hc) (fourier_of_lemma22 hd hf)

theorem main_from_two_inputs
    (primeRoots : ∀ (d : ℕ) (F : Polynomial ℤ), 2 ≤ d → F.natDegree = d →
      Irreducible (F.map (Int.castRingHom ℚ)) → PrimeRootEstimate F)
    (expSums : ∀ (d : ℕ) (F : Polynomial ℤ), 2 ≤ d → F.natDegree = d →
      Irreducible (F.map (Int.castRingHom ℚ)) → Lemma22 F d) :
    MainStatement := by
  intro d F hd hdeg hirr
  exact main_from_lemma22 hd hdeg hirr (primeRoots d F hd hdeg hirr) (expSums d F hd hdeg hirr)

end PrimeFactors
