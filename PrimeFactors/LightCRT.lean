import PrimeFactors.Construct
import PrimeFactors.Mass

/-!
# A distinguished prime with bounded shift mass

For two different squarefree moduli of equal width, choose a prime on
the left that does not occur on the right. Its period is coprime to
every remaining period, even when the two moduli share other primes.
-/

noncomputable section
namespace PrimeFactors
open Real Finset
open scoped ComplexConjugate

def LightData (d : ℕ) (B : ℝ) (f : ℤ → ℂ) : Prop :=
  ∃ (p : ℕ) (P : List PeriodFactor) (W : ℤ → ℂ),
    f = withFactors P W ∧ p.Prime ∧ P.length ≤ 2 * (d * (d - 1)) + 3 ∧
    B ^ (0.5 - delta d) ≤ (p : ℝ) ∧ (p : ℝ) ≤ B ^ (0.5 + delta d) ∧
    (∀ e ∈ P, (e.1 : ℝ) ≤ B ^ (0.5 + delta d) ∧ Nat.Coprime e.1 p ∧
      (∀ t, ‖e.2 t‖ ≤ 1) ∧ Function.Periodic e.2 (e.1 : ℤ)) ∧
    (∀ t, ‖W t‖ ≤ 1) ∧ Function.Periodic W (p : ℤ) ∧ lightWave d p W

theorem lightData_rowV {d : ℕ} {B : ℝ} {b j : ℤ} {m G : ℤ → ℤ} {h : ℕ}
    {i i' : ℕ × ℕ} (hne : i.1 ≠ i'.1)
    (hs : Squarefree i.1) (hs' : Squarefree i'.1)
    (hc : i.1.primeFactors.card = width d) (hc' : i'.1.primeFactors.card = width d)
    (hb : ∀ q ∈ i.1.primeFactors, B ^ (0.5 - delta d) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ B ^ (0.5 + delta d))
    (hb' : ∀ q ∈ i'.1.primeFactors, B ^ (0.5 - delta d) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ B ^ (0.5 + delta d))
    (hw : ∀ q ∈ i.1.primeFactors, SplitFactor q d (localV b j m G h i q))
    (hw' : ∀ q ∈ i'.1.primeFactors, SplitFactor q d (localV b j m G h i' q))
    (hl : ∀ q ∈ i.1.primeFactors, lightWave d q (localV b j m G h i q)) :
    LightData d B (fun t => rowV b j m G h i t * conj (rowV b j m G h i' t)) := by
  obtain ⟨p,hp,hp'⟩ := exclusive_prime hs hs' (hc.trans hc'.symm) hne
  let f : ℕ → PeriodFactor := fun q => (q, localV b j m G h i q)
  let g : ℕ → PeriodFactor := fun q => (q, fun t => conj (localV b j m G h i' q t))
  let P := (i.1.primeFactors.erase p).toList.map f ++ i'.1.primeFactors.toList.map g
  have hprime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨hbound,hper⟩ := splitFactor_bounds (hw p hp)
  refine ⟨p,P,localV b j m G h i p,?_,hprime,?_,(hb p hp).1,(hb p hp).2,?_,
    hbound,hper,hl p hp⟩
  · funext t
    rw [rowV_prod _ _ _ _ _ hs, rowV_prod _ _ _ _ _ hs', map_prod,
      ← mul_prod_erase _ (fun q => localV b j m G h i q t) hp, mul_assoc]
    simp only [withFactors, P, List.map_append, List.prod_append, List.map_map,
      prod_map_toList, Function.comp_def, f, g]
  · simp only [P, List.length_append, List.length_map, length_toList,
      card_erase_of_mem hp, hc, hc', width]
    omega
  · intro e he
    simp only [P, List.mem_append, List.mem_map, mem_toList, mem_erase] at he
    rcases he with ⟨q,⟨hne',hq⟩,rfl⟩ | ⟨q,hq,rfl⟩
    · exact ⟨(hb q hq).2, (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq) hprime).mpr
        hne', splitFactor_bounds (hw q hq)⟩
    · obtain ⟨hbound',hper'⟩ := splitFactor_bounds (hw' q hq)
      have hne' : q ≠ p := fun e => hp' (e ▸ hq)
      refine ⟨(hb' q hq).2, (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq) hprime).mpr
        hne', ?_, ?_⟩
      · intro t
        simp only [g, Complex.norm_conj]
        exact hbound' t
      · intro t
        exact congrArg (fun z : ℂ => conj z) (hper' t)

/-- Use the full width of the short prime bands in the estimates for
the shift mass. -/
theorem sharp_prime_bounds {F : Polynomial ℤ} {d : ℕ} {X : ℝ} {b : ℕ × ℕ} {i : RootPair}
    (hd : 2 ≤ d) (hx : 1 < X) (hl : 3 ≤ Real.log X)
    (hi : i ∈ (block (samples F d X) X b).image rightRoot) :
    ∀ q ∈ i.1.primeFactors, boxB d X b ^ (0.5 - delta d) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ boxB d X b ^ (0.5 + delta d) := by
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hi
  obtain ⟨hmem,hcell⟩ := mem_filter.mp hx'
  have hset := (mem_tuples.mp (mem_sample_tuple hmem)).2.1
  have hb : b ∈ boxes (samples F d X) X := mem_image.mpr ⟨x,hmem,hcell⟩
  have hU := boxB_upper hd hx hl hb
  intro q hq
  change q ∈ (∏ r ∈ x.1.2, r).primeFactors at hq
  rw [Nat.primeFactors_prod (fun r hr => (hset r hr).1)] at hq
  obtain ⟨_,hlo,hhi⟩ := hset q hq
  have hx0 := zero_lt_one.trans hx
  have hs := scale_pos_cast d
  have hδ := delta_pos d
  have hδ' : delta d ≤ 0.5 := by
    have h : 1 ≤ (scale d : ℝ) := Nat.one_le_cast.mpr (scale_pos d)
    have hw : 1 ≤ (4 : ℝ) ^ width d := one_le_pow₀ (by norm_num)
    rw [delta, div_le_iff₀ (denom_pos d)]
    unfold denom
    nlinarith
  constructor
  · refine (rpow_le_rpow (zero_le_one.trans (boxB_ge_one hd hx _)) hU
      (sub_nonneg.mpr hδ')).trans (le_trans ?_ hlo)
    rw [← rpow_mul hx0.le]
    apply rpow_le_rpow_of_exponent_le hx.le
    unfold upperExp lowerExp
    field_simp
    nlinarith
  · refine hhi.le.trans (le_trans ?_ (rpow_le_rpow (by positivity)
      (boxB_floor hd hx _) (by positivity : (0 : ℝ) ≤ 0.5 + delta d)))
    rw [← rpow_mul hx0.le]
    apply rpow_le_rpow_of_exponent_le hx.le
    unfold upperExp lowerExp
    field_simp
    nlinarith

end PrimeFactors
