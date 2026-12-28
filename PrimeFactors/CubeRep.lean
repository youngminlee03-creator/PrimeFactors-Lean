import PrimeFactors.CubeBase

/-!
# Small representatives modulo a nonzero ideal

Find a short nonzero x in the ideal by pigeonhole. For m = |N(x)|, write
m = xz, and reduce the coefficients of zy modulo m. Dividing the resulting
identity by m bounds a representative of the class of y.
-/

noncomputable section
namespace PrimeFactors
namespace NormCube

open NumberField Ideal Finset Module Real
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- An integral constant controlling products in the chosen coordinates. -/
def mulBound (K : Type) [Field K] [NumberField K] : ℕ :=
  1 + ∑ k, ∑ i, ∑ j, (coord K (basis K i * basis K j) k).natAbs

theorem mulBound_pos (K : Type) [Field K] [NumberField K] : 1 ≤ mulBound K :=
  Nat.le_add_right _ _

private theorem prod_expansion (x y : 𝓞 K) (k : Ix K) :
    coord K (x * y) k =
      ∑ i, ∑ j, coord K y j * (coord K x i * coord K (basis K i * basis K j) k) := by
  conv => lhs; rw [← expansion x, ← expansion y]
  rw [sum_mul]
  simp only [mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_zsmul,
    sum_apply, Pi.smul_apply]
  simp only [zsmul_eq_mul, Int.cast_id]

private theorem prod_bound {x y : 𝓞 K} {X Y : ℤ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx : ∀ i, |coord K x i| ≤ X) (hy : ∀ i, |coord K y i| ≤ Y) (k : Ix K) :
    |coord K (x * y) k| ≤ X * Y * mulBound K := by
  have hk : ∑ i, ∑ j, |coord K (basis K i * basis K j) k| ≤ (mulBound K : ℤ) := by
    simp only [mulBound, Nat.cast_add, Nat.cast_one, Nat.cast_sum, Int.natCast_natAbs]
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    exact single_le_sum (f := fun r => ∑ i, ∑ j, |coord K (basis K i * basis K j) r|) (fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => abs_nonneg _) (mem_univ k)
  rw [prod_expansion]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (mul_nonneg hX hY))
  simp only [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
  rw [abs_mul, abs_mul, ← mul_assoc, mul_comm |coord K y j|]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hx i) (hy j) (abs_nonneg _) hX) (abs_nonneg _)

private theorem short_element {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) :
    ∃ x ∈ J, x ≠ 0 ∧
      ∀ i, |coord K x i| ≤ (⌊(absNorm J : ℝ) ^ (1 / (finrank ℚ K : ℝ))⌋₊ : ℤ) := by
  let u := (absNorm J : ℝ) ^ (1 / (finrank ℚ K : ℝ))
  have hu : 0 ≤ u := by unfold u; positivity
  have hd : 0 < finrank ℚ K := Module.finrank_pos
  have hpow : u ^ finrank ℚ K = absNorm J := by
    unfold u
    rw [one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hd.ne']
  let S := cube (0 : 𝓞 K) (⌊u⌋₊ + 1)
  haveI := (absNorm_ne_zero_iff J).mp (mt absNorm_eq_zero_iff.mp hJ)
  letI := Fintype.ofFinite (𝓞 K ⧸ J)
  have hcard : Fintype.card (𝓞 K ⧸ J) < Fintype.card ↥S := by
    rw [← Nat.card_eq_fintype_card, card_quot, Fintype.card_coe, cube_card]
    have hlt := pow_lt_pow_left₀ (Nat.lt_floor_add_one u) hu hd.ne'
    rw [hpow] at hlt
    exact_mod_cast hlt
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : ↥S => Ideal.Quotient.mk J x) hcard
  refine ⟨a.val-b.val, Ideal.Quotient.eq.mp he, sub_ne_zero.mpr (fun h => hab (Subtype.ext h)), ?_⟩
  intro i
  have ha := mem_cube.mp a.2 i
  have hb := mem_cube.mp b.2 i
  rw [sub_zero] at ha hb
  rw [map_sub, Pi.sub_apply, abs_sub_le_iff]
  change _ ≤ (⌊u⌋₊ : ℤ) ∧ _ ≤ (⌊u⌋₊ : ℤ)
  omega
private theorem small_repr {J : Ideal (𝓞 K)} {x : 𝓞 K} {X : ℕ}
    (hx : x ∈ J) (hx0 : x ≠ 0) (hX : ∀ i, |coord K x i| ≤ X) (q : 𝓞 K ⧸ J) :
    ∃ y : 𝓞 K, Ideal.Quotient.mk J y = q ∧ ∀ i, |coord K y i| ≤ (mulBound K * X : ℕ) := by
  let m := absNorm (Ideal.span {x})
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h =>
    hx0 (Ideal.span_singleton_eq_bot.mp (absNorm_eq_zero_iff.mp h)))
  have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
  obtain ⟨z, hz⟩ : x ∣ (m : 𝓞 K) := Ideal.mem_span_singleton.mp (absNorm_mem _)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  let b := (coord K).symm (fun i => coord K (z*y) i / (m : ℤ))
  let a := (coord K).symm (fun i => coord K (z*y) i % (m : ℤ))
  have ha : ∀ i, |coord K a i| ≤ (m : ℤ) := by
    intro i
    have hi := Int.emod_lt (coord K (z*y) i) hm'.ne'
    rw [Int.natCast_natAbs, abs_of_pos hm'] at hi
    rw [show coord K a = _ from (coord K).apply_symm_apply _,
      abs_of_nonneg (Int.emod_nonneg _ hm'.ne')]
    exact hi.le
  have he : a + m • b = z * y := by
    apply (coord K).injective
    ext i
    simp only [a, b, map_add, map_nsmul, LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply]
    rw [nsmul_eq_mul]
    exact Int.emod_add_mul_ediv _ _
  have he' : m • (y - x * b) = x * a := by
    rw [eq_sub_of_add_eq he, smul_sub, mul_sub, mul_smul_comm, ← mul_assoc, ← hz, nsmul_eq_mul]
  refine ⟨y - x * b, Eq.symm (Ideal.Quotient.eq.mpr ?_), ?_⟩
  · rw [sub_sub_cancel]
    exact J.mul_mem_right b hx
  intro i
  have h := prod_bound (Int.natCast_nonneg X) hm'.le hX ha i
  rw [← he', map_nsmul, Pi.smul_apply, nsmul_eq_mul, abs_mul, abs_of_pos hm'] at h
  apply le_of_mul_le_mul_left _ hm'
  refine h.trans_eq ?_
  rw [Int.natCast_mul]
  ring

theorem representatives {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) :
    ∃ U : ℕ, (U : ℝ) ≤ mulBound K * (absNorm J : ℝ) ^ (1 / (finrank ℚ K : ℝ)) ∧
      ∃ r : 𝓞 K ⧸ J → 𝓞 K, (∀ q, Ideal.Quotient.mk J (r q) = q) ∧
        ∀ q i, |coord K (r q) i| ≤ U := by
  obtain ⟨x, hx, hx0, hX⟩ := short_element hJ
  choose r hr hu using small_repr hx hx0 hX
  refine ⟨_, ?_, r, hr, hu⟩
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)

end NormCube

end PrimeFactors
