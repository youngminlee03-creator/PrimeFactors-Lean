import PrimeFactors.Discard
import PrimeFactors.RowBounds
import PrimeFactors.WeilReduction
import PrimeFactors.PrimeReduction

/-! The only analytic input here is the indicated character sum over the
prime field. The short norm parameters, congruence classes, local
factors and bounds for discarded samples are constructed below. -/
noncomputable section
namespace PrimeFactors
open Real Finset Filter

def RowSplits (a : Assignment) (s : Finset Sample) (d h l : ℕ) : Prop :=
  ∀ i ∈ a.rightSet s l, ∀ q ∈ i.1.primeFactors,
    let R := a.row l
    SplitFactor q d (localV R.b R.j R.m R.G h i q)

/-- In Lemma 3.2 the weight vanishes unless the quotient of the norm by
the signed cofactor is a positive prime. -/
def PrimeSupport (a : Assignment) (s : Finset Sample) (h : ℕ) : Prop :=
  ∀ l c t, a.coeff s h l c t ≠ 0 →
    ∃ p : ℕ, p.Prime ∧ (a.row l).j ≠ 0 ∧ (a.row l).m t = (a.row l).j * p

theorem prime_support {F : Polynomial ℤ} {d h : ℕ} {X B C : ℝ} {a : Assignment}
    {s : Finset Sample} (hd : 2 ≤ d) (hx : 1 < X) (hsub : s ⊆ samples F d X)
    (hf : a.fits s B C d) : PrimeSupport a s h := by
  classical
  intro l c t hn
  have he : ∃ x, a.active s l t x := by
    by_contra h
    exact hn (by rw [Assignment.coeff, dif_neg h])
  obtain ⟨x,hx',hl,ht,_⟩ := he
  obtain ⟨_,_,_,hj,hm,_⟩ := hf _ hx'
  rw [hl] at hj hm
  rw [ht] at hm
  refine ⟨x.1,?_,hj,hm⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
  exact (sample_crt hd hx (hsub hi)).1

/-- Retain the actual row parameters as well as the individual split factors.
The extra information lets us average the complete sums over Q. -/
def ConcreteBox (d : ℕ) (B Y C : ℝ) (h : ℕ) (s : Finset Sample) (a : Assignment) : Prop :=
  let r := a.makeRow s h
  let T := a.kept s
  PrimeSupport a s h ∧
  (a.n : ℝ) ≤ C * B ^ ((d : ℝ) - 1) ∧
  (∀ i ∈ range a.n, (r i).bounds d B Y C RationalData ∧ RowSplits a s d h i) ∧
  T ⊆ s ∧ ((s \ T).card : ℝ) ≤ C * B ^ ((d : ℝ) - 0.48) * Y ∧
  Set.InjOn a.assign ↑T ∧ (∀ i ∈ T, a.assign i ∈ slots a.n r B) ∧
  (∀ x ∈ slots a.n r B, x ∉ T.image a.assign → slotValue r x = 0) ∧
  (∀ i ∈ T, PhaseData d B C h i (slotValue r (a.assign i)))

theorem concrete_boxes {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ b ∈ boxes (samples F d X) X,
      ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ boxB d X b ^ saving d →
        ∃ a, ConcreteBox d (boxB d X b) (boxY d X b) C h (block (samples F d X) X b) a := by
  obtain ⟨K,_,_,θ,hθ,hmin,hθd,c,M,hc,hM,hshort⟩ :=
    short_parametrization_of_irreducible hd hdeg hirr
  let Z := (F.leadingCoeff.natAbs : ℝ) * M
  let D := rowCoeff d c
  let T := discardCoeff d D
  obtain ⟨C,hC1,hCM,hCZ,hCD,hCT,hCd⟩ : ∃ C : ℝ,
      1 ≤ C ∧ M ≤ C ∧ Z ≤ C ∧ D ≤ C ∧ T ≤ C ∧ 2 * (d:ℝ) ^ width d ≤ C := by
    refine ⟨max 1 (max M (max Z (max D (max T (2 * (d:ℝ) ^ width d))))),?_⟩
    simp only [le_max_iff]
    grind
  have hrow := row_bounds_eventually hd hdeg hθ hmin hθd c M C hM hCZ hCd
  have hs := scale_pos_cast d
  have hδ := delta_pos d
  have hL : 0 < lowerExp d := by unfold lowerExp; positivity
  have hlim := tendsto_rpow_atTop (show 0 < 2 * lowerExp d by positivity)
  have hlim' := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.48)).comp hlim
  refine ⟨C,hC1,?_⟩
  filter_upwards [hrow, eventually_gt_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop 3,
    (tendsto_rpow_atTop hL).eventually (eventually_gt_atTop (F.leadingCoeff.natAbs:ℝ)),
    (tendsto_rpow_atTop hL).eventually (eventually_gt_atTop c),
    hlim.eventually (eventually_gt_atTop C), hlim'.eventually (eventually_gt_atTop c)]
    with X hrows hx hl hlarge hcl hbc hbc'
  intro b hb h hh hu
  let s := block (samples F d X) X b
  let B := boxB d X b
  have hfloor := boxB_floor hd hx b
  have hB : 1 < B := hC1.trans_lt (hbc.trans_le hfloor)
  have hB0 := zero_lt_one.trans hB
  have hx0 := zero_lt_one.trans hx
  have hY : 0 ≤ boxY d X b := (rpow_pos_of_pos hx0 _).le.trans (le_max_right _ _)
  have hz : Z ≤ B := hCZ.trans (hbc.le.trans hfloor)
  have hq : c < B ^ (0.48:ℝ) := hbc'.trans_le
    (rpow_le_rpow (by positivity) hfloor (by norm_num))
  obtain ⟨a,hf,hn,hr⟩ := actual_assignment hd hdeg hx hl hc.le hcl hshort b
  have sub : s ⊆ samples F d X := filter_subset _ _
  have hf' := Assignment.fits_mono hf hB.le hCM
  refine ⟨a, prime_support hd hx sub hf, ?_, fun l hl' =>
    hrows b hb h hh hu a l (hr l hl'), filter_subset _ _, ?_, Assignment.assign_inj hd hx sub hf,
    Assignment.maps_slots hf h, Assignment.unassigned_zero hd hx rfl a h, ?_⟩
  · exact hn.trans (mul_le_mul_of_nonneg_right hCD (rpow_pos_of_pos hB0 _).le)
  · have he := Assignment.kept_bound hd hdeg hx hl hlarge hB hz hc.le rfl hf hn hr
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCT (rpow_pos_of_pos hB0 _).le) hY)
  · intro i hi
    exact Assignment.slot_phase hd hx sub hf' h hi
      (Assignment.row_j_coprime hd hdeg hx hl hlarge hq rfl hf hr i hi)

theorem actual_index_input {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    IndexInput F d := by
  obtain ⟨C,hC,h⟩ := concrete_boxes hd hdeg hirr
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with X hX
  intro b hb m hm hu
  obtain ⟨a,_,hn,hr,ht⟩ := hX b hb m hm hu
  let s := block (samples F d X) X b
  exact ⟨a.n, a.makeRow s m, a.kept s, a.assign, hn, fun i hi => (hr i hi).1, ht⟩

theorem exponential_sum_of_weil {F : Polynomial ℤ} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    (bw : PolynomialFractionWeil) : Lemma22 F d :=
  lemma22_of_separation hd (separation_of_rational (simplePoleWeil_of_polynomialFraction bw) hd
    (separation_of_index hd hdeg (actual_index_input hd hdeg hirr)))

theorem main_of_weil (bw : PolynomialFractionWeil) : MainStatement :=
  main_of_exponential_estimate fun _ _ hd hdeg hirr => exponential_sum_of_weil hd hdeg hirr bw

end PrimeFactors
