import PrimeFactors.ScalarOrthogonality
import PrimeFactors.Rational

/-!
# Averaging a differenced phase over all nonzero scalars

The pole set can shrink under differencing. Descending the surviving poles
to a proper fraction controls its fibres even when further points are excluded
by the original zero convention.
-/

noncomputable section
namespace PrimeFactors
open Finset Polynomial

section PoleSum

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [DecidableEq K]

theorem scalar_pole_first_moment {χ : K → ℂ} (hχ : PrimeCharacter χ)
    {s e : Finset K} {f : K → K} (hs : s ⊆ e) (hf : IsPoleSupport f s) (hc : 1 ≤ s.card)
    (hF : ∀ x, f (x ^ p) = f x ^ p) :
    (∑ a ∈ Ico 1 p, ‖∑ i ∈ range p, localWave χ e f (i : ℤ) ^ a‖) ≤
      (s.card : ℝ) * (p : ℝ) ^ (1.5 : ℝ) := by
  obtain ⟨A,B,_,_,hcop,hlt,hdeg,heval⟩ := pole_fraction_descent hf hc hF
  let j := primeInclusion K p
  let u := univ.filter fun x : ZMod p => j x ∉ e
  let g (x : ZMod p) := A.eval x / B.eval x
  have hzero (x : K) (h : x ∉ s) : f x = 0 :=
    Classical.byContradiction fun hg => h ((hf x).mpr hg)
  have hgood (x : ZMod p) (hx : x ∈ u) : B.eval x ≠ 0 := by
    intro he
    exact (mem_filter.mp hx).2 (hs ((heval x).1.mp he))
  have hu : u.card ≤ p := (card_le_univ _).trans_eq (ZMod.card _)
  have hfib (z : ZMod p) : (u.filter fun y => g y = z).card ≤ s.card :=
    (proper_fraction_fibres hcop hlt hgood z).trans_eq hdeg
  refine le_trans (le_of_eq ?_) (scalar_first_moment u g (hχ.restrict (p := p)) hu hfib)
  refine sum_congr rfl fun a ha => congrArg norm ?_
  have ha0 : a ≠ 0 := Nat.ne_of_gt (mem_Ico.mp ha).1
  unfold u
  rw [sum_filter, ← sum_range_primeField]
  refine sum_congr rfl fun i _ => ?_
  have he := (heval (i : ZMod p)).2
  rw [map_natCast] at he
  simp only [localWave, Int.cast_natCast, j, map_natCast]
  by_cases hi : (i : K) ∈ e
  · simp [hi, zero_pow ha0]
  · have hn : (i : K) ∉ s := fun h => hi (hs h)
    rw [if_neg hi, if_pos hi, ← poleSum_of_subset hs hzero, ← he hn]

theorem scalar_diff_first_moment {d : ℕ} (hd : 2 ≤ d) {χ : K → ℂ} (hχ : PrimeCharacter χ)
    {E s : Finset K} {f : K → K} (hs : s ⊆ E) (hf : IsPoleSupport f s)
    (hc : s.card = d - 1) (hF : ∀ x, f (x ^ p) = f x ^ p)
    (vs : List ℤ) (hvs : ∀ v ∈ vs, ¬ (p : ℤ) ∣ v)
    (hsize : (d-1) * 2 ^ vs.length < p) :
    (∑ a ∈ Ico 1 p, ‖∑ i ∈ range p, iterDiff vs (localWave χ E f) (i : ℤ) ^ a‖) ≤
      (((d-1) * 2 ^ vs.length : ℕ) : ℝ) * (p : ℝ) ^ (1.5 : ℝ) := by
  have hzero (x : K) (hx : x ∉ E) : f x = 0 :=
    Classical.byContradiction fun h => hx (hs ((hf x).mpr h))
  have hv : ∀ v ∈ vs.map (fun v : ℤ => (v : K)), v ≠ 0 := by
    intro v h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact mt (CharP.intCast_eq_zero_iff K p w).mp (hvs w hw)
  obtain ⟨e,_,hg,hw⟩ := iterDiff_localWave χ hχ.sub E f hzero vs
  obtain ⟨t,ht,ht₁,ht₂⟩ := lemma33_pole_count (ℓ := p) hd hf hc _ hv
    (by rwa [List.length_map])
  rw [List.length_map] at ht₂
  have hsub : t ⊆ e := by
    intro x hx
    by_contra h
    exact (ht x).mp hx (hg x h)
  rw [hw]
  exact (scalar_pole_first_moment hχ hsub ht ht₁ (diff_frobenius vs hF)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht₂) (by positivity))

end PoleSum

theorem scalar_split_first_moment {p d : ℕ} {W : ℤ → ℂ} (hp : p.Prime) (hd : 2 ≤ d)
    (hw : SplitFactor p d W) (vs : List ℤ) (hvs : ∀ v ∈ vs, ¬ (p : ℤ) ∣ v)
    (hsize : (d-1) * 2 ^ vs.length < p) :
    (∑ a ∈ Ico 1 p, ‖∑ i ∈ range p, iterDiff vs W (i : ℤ) ^ a‖) ≤
      (((d-1) * 2 ^ vs.length : ℕ) : ℝ) * (p : ℝ) ^ (1.5 : ℝ) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨L,_,_,_,χ,R,z₀,c,D,u,g,hχ,hcard,hz,hdeg,hD,hc,hu,hR,hup,hzp,hcp,hDp,rfl⟩ := hw
  let E := R.image (fun z => -u z)
  let N := C c * (C (D*z₀) - g.comp (-X))
  obtain ⟨hE,he,hN,hn⟩ := lemma33_numerator hz hdeg hD hc hu
  have hneg (z : L) : (-u z) ^ p = -(u z ^ p) := map_neg (frobenius L p) _
  have hEp : ∀ x ∈ E, x ^ p ∈ E := by
    intro x hx
    obtain ⟨z, hz', rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨z ^ p, hR z hz', by rw [hup z hz', hneg]⟩
  have hNp : ∀ x ∈ E, N.eval (x^p) = N.eval x ^ p := by
    intro x hx
    obtain ⟨z, hz', rfl⟩ := mem_image.mp hx
    rw [hneg, ← hup z hz']
    simp only [N, eval_mul, eval_C, eval_sub, eval_comp, eval_neg, eval_X, neg_neg,
      hu z hz', hu _ (hR z hz'), mul_pow, sub_pow_char, hcp, hDp, hzp]
  rw [rationalWave_eq χ E N hN]
  exact scalar_diff_first_moment hd hχ (erase_subset _ _) (residueCoeff_support hn)
    (by rw [card_erase_of_mem he, hE, hcard]) (residueCoeff_frobenius hEp hNp) vs hvs hsize

end PrimeFactors
