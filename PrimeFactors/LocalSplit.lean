import PrimeFactors.CRTFactors
import PrimeFactors.LocalCharacter

/-!
# Local shape of the CRT factors

The interpolation identity makes the reduced conjugates distinct. This
identifies both the exceptional set of the modular inverse and the denominator
of the rational phase after cancellation of the constant factors.
-/

noncomputable section
namespace PrimeFactors
open Polynomial Finset

theorem splitFactor_localV {L : Type} [Field L] {q d : ℕ} [Fact q.Prime] [CharP L q]
    {a b D j : ℤ} {m : ℤ → ℤ} {g : Polynomial ℤ} {h : ℕ} {i : ℕ × ℕ}
    {R : Finset L} {u : L → L}
    (hb : b = a * D) (hcard : R.card = d)
    (hz₀ : (a : L) * (i.2 : L) ∈ R)
    (hg : g.natDegree < d)
    (hu : ∀ z ∈ R, (g.map (Int.castRingHom L)).eval (u z) = (D : L) * z)
    (hR : ∀ z ∈ R, z ^ q ∈ R)
    (hup : ∀ z ∈ R, u (z ^ q) = u z ^ q)
    (hm : ∀ t : ℤ, (m t : L) = ∏ z ∈ R, ((t : L) + u z))
    (hb0 : (b : L) ≠ 0) (hh : (h : L) ≠ 0) (hj : (j : L) ≠ 0)
    (hQ : ((i.1 / q : ℕ) : L) ≠ 0) :
    SplitFactor q d (localV b j m (fun t => g.eval (-t)) h i q) := by
  classical
  let z₀ := (a : L) * (i.2 : L)
  let c := ((h : L) * (j : L)) / (((i.1 / q : ℕ) : L) * (b : L))
  have hD : (D : L) ≠ 0 := by
    intro he
    apply hb0
    rw [hb, Int.cast_mul, he, mul_zero]
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero hh hj) (mul_ne_zero hQ hb0)
  obtain ⟨χ,hχ,hval⟩ := exists_primeCharacter L q
  refine ⟨L,inferInstance,inferInstance,inferInstance,χ,R,z₀,c,(D : L),u,g.map (Int.castRingHom L), hχ,hcard,hz₀,
    natDegree_map_le.trans_lt (hg.trans_eq hcard.symm), hD,hc,hu,hR,hup,?_,?_,?_,?_⟩
  · unfold z₀
    rw [← frobenius_def, map_mul, map_intCast, map_natCast]
  · unfold c
    rw [← frobenius_def, map_div₀, map_mul, map_mul, map_intCast, map_intCast,
      map_natCast, map_natCast]
  · rw [← frobenius_def, map_intCast]
  let E := R.image (fun z => -u z)
  have hinj : Set.InjOn (fun z => -u z) (↑R : Set L) := by
    intro z hz w hw he
    apply mul_left_cancel₀ hD
    rw [← hu z hz, ← hu w hw, show u z = u w from neg_injective he]
  funext t
  have hprod : (∏ z ∈ E, ((t : L) - z)) = (m t : L) := by
    unfold E
    rw [prod_image hinj, hm]
    simp only [sub_neg_eq_add]
  have hbad : (m t : L) = 0 ↔ (t : L) ∈ E := by
    rw [← hprod, prod_eq_zero_iff]
    simp [sub_eq_zero]
  have hden : ((i.1 / q : ℕ) : L) * (b : L) * (m t : L) = 0 ↔ (t : L) ∈ E := by
    rw [mul_eq_zero, or_iff_right (mul_ne_zero hQ hb0), hbad]
  have hev : (g.map (Int.castRingHom L)).eval (-(t : L)) = ((g.eval (-t) : ℤ) : L) := by
    rw [eval_map, ← Int.cast_neg]
    exact eval₂_hom (Int.castRingHom L) (-t)
  have hz : (D : L) * z₀ = (b : L) * i.2 := by
    rw [hb, Int.cast_mul]
    unfold z₀
    ring
  rw [localV, modWave_eq_character hval, rationalWave, hprod]
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, hden, eval_mul, eval_C, eval_sub,
    eval_comp, eval_neg, eval_X, hev, hz]
  split
  · rfl
  · congr 1
    unfold c
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem splitFactor_localV_of_not_dvd {L : Type} [Field L] {q d : ℕ} [Fact q.Prime] [CharP L q]
    {a b D j : ℤ} {m : ℤ → ℤ} {g : Polynomial ℤ} {h : ℕ} {i : ℕ × ℕ}
    {R : Finset L} {u : L → L}
    (hb : b = a * D) (hcard : R.card = d)
    (hz₀ : (a : L) * (i.2 : L) ∈ R)
    (hg : g.natDegree < d)
    (hu : ∀ z ∈ R, (g.map (Int.castRingHom L)).eval (u z) = (D : L) * z)
    (hR : ∀ z ∈ R, z ^ q ∈ R)
    (hup : ∀ z ∈ R, u (z ^ q) = u z ^ q)
    (hm : ∀ t : ℤ, (m t : L) = ∏ z ∈ R, ((t : L) + u z))
    (hb0 : ¬ (q : ℤ) ∣ b) (hh : ¬ q ∣ h) (hj : ¬ (q : ℤ) ∣ j) (hQ : ¬ q ∣ i.1 / q) :
    SplitFactor q d (localV b j m (fun t => g.eval (-t)) h i q) :=
  splitFactor_localV hb hcard hz₀ hg hu hR hup hm
    (mt (CharP.intCast_eq_zero_iff L q b).mp hb0) (mt (CharP.cast_eq_zero_iff L q h).mp hh)
    (mt (CharP.intCast_eq_zero_iff L q j).mp hj) (mt (CharP.cast_eq_zero_iff L q _).mp hQ)

end PrimeFactors
