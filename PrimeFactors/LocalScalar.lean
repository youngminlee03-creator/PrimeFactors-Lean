import PrimeFactors.ScalarCount
import PrimeFactors.Additive
import PrimeFactors.LocalCharacter
import PrimeFactors.RightCount

/-! Changing the cofactor Q/q at one fixed root modulo q amounts to
raising a fixed local factor to a nonzero power modulo q. -/
noncomputable section
namespace PrimeFactors
open Finset
open scoped Classical

def unitPart (i : RootPair) (q : ℕ) := ((i.1 / q : ℕ) : ZMod q)

theorem unitPart_ne {i : RootPair} {q : ℕ} (hs : Squarefree i.1)
    (hq : q ∈ i.1.primeFactors) : unitPart i q ≠ 0 := by
  rw [unitPart, Ne, ZMod.natCast_eq_zero_iff]
  exact mt (Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_primeFactors hq)).mp
    ((Nat.squarefree_iff_prime_squarefree.mp hs) q (Nat.prime_of_mem_primeFactors hq))

theorem localV_scale {i i' : RootPair} {q : ℕ} [Fact q.Prime]
    (hi : unitPart i q ≠ 0) (hi' : unitPart i' q ≠ 0)
    (hr : i.2 % q = i'.2 % q) (b j : ℤ) (m G : ℤ → ℤ) (h : ℕ) :
    localV b j m G h i q =
      fun t => (localV b j m G h i' q t) ^ (unitPart i' q / unitPart i q).val := by
  obtain ⟨ψ,hψ,hval⟩ := exists_primeCharacter (ZMod q) q
  obtain ⟨χ,_,he⟩ := exists_addChar hψ
  have hr' : (i.2 : ZMod q) = i'.2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr
  have ha := (ZMod.val_ne_zero _).mpr (div_ne_zero hi' hi)
  funext t
  rw [localV, localV, modWave_eq_character hval, modWave_eq_character hval]
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, hr', mul_assoc]
  unfold unitPart at *
  by_cases hz : (b : ZMod q) * (m t : ZMod q) = 0
  · simp [hz, zero_pow ha]
  rw [if_neg (mul_ne_zero hi hz), if_neg (mul_ne_zero hi' hz), ← he, ← he,
    ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  congr 1
  field_simp


theorem bad_cofactor_cover {q d : ℕ} {F : Polynomial ℤ} {s : Finset RootPair}
    {b j : ℤ} {m G : ℤ → ℤ} {h : ℕ} (he : ScalarEstimate d)
    (hq : q.Prime) (hl : (d - 1) * 2 ^ (2 * (d * (d-1)) + 3) < q)
    (hr : rho F q ≤ d) (hs : ∀ i ∈ s, q ∈ i.1.primeFactors →
      Squarefree i.1 ∧ i.2 ∈ rootResidues F i.1 ∧ SplitFactor q d (localV b j m G h i q)) :
    ∃ T : Finset ℕ, (T.card : ℝ) ≤ (d : ℝ) * scalarCoeff d * (q:ℝ) ^ (0.75:ℝ) ∧
      ∀ i ∈ s, q ∈ i.1.primeFactors → ¬ lightWave d q (localV b j m G h i q) →
        (i.1 / q) % q ∈ T := by
  letI : Fact q.Prime := ⟨hq⟩
  let W (i : RootPair) := localV b j m G h i q
  have ht (r : ℕ) : ∃ T : Finset ℕ, (T.card : ℝ) ≤ scalarCoeff d * (q:ℝ) ^ (0.75:ℝ) ∧
      ∀ i ∈ s, q ∈ i.1.primeFactors → i.2 % q = r → ¬ lightWave d q (W i) →
        (i.1 / q) % q ∈ T := by
    by_cases hx : ∃ i ∈ s, q ∈ i.1.primeFactors ∧ i.2 % q = r
    · obtain ⟨i₀,hi₀,hq₀,rfl⟩ := hx
      obtain ⟨hs₀,_,hw⟩ := hs i₀ hi₀ hq₀
      have hn₀ := unitPart_ne hs₀ hq₀
      let U := (Ico 1 q).filter fun a : ℕ => ¬ lightWave d q (fun t => W i₀ t ^ a)
      let f := fun a : ℕ => (unitPart i₀ q / (a : ZMod q)).val
      refine ⟨U.image f, (Nat.cast_le.mpr card_image_le).trans
        (bad_scalar_count he hq hl hw), ?_⟩
      intro i hi hqi hri hbad
      have hn := unitPart_ne (hs i hi hqi).1 hqi
      let a := unitPart i₀ q / unitPart i q
      have ha : a.val ≠ 0 := (ZMod.val_ne_zero _).mpr (div_ne_zero hn₀ hn)
      refine mem_image.mpr ⟨a.val, mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr ha,
        ZMod.val_lt a⟩, ?_⟩, ?_⟩
      · unfold W at hbad
        rw [localV_scale hn hn₀ hri] at hbad
        exact hbad
      · unfold f
        rw [ZMod.natCast_zmod_val,
          show unitPart i₀ q / a = unitPart i q by unfold a; field_simp]
        exact ZMod.val_natCast _ _
    · refine ⟨∅, ?_, fun i hi hq' hri _ => (hx ⟨i,hi,hq',hri⟩).elim⟩
      rw [card_empty, Nat.cast_zero]
      exact mul_nonneg (scalarCoeff_nonneg d) (by positivity)
  choose T hsize hmem using ht
  refine ⟨(rootResidues F q).biUnion T, ?_, ?_⟩
  · refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum fun r _ => hsize r).trans ?_
    rw [sum_const,nsmul_eq_mul,card_rootResidues, mul_assoc (d:ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr)
      (mul_nonneg (scalarCoeff_nonneg d) (by positivity))
  · intro i hi hqi hbad
    have hroot := (hs i hi hqi).2.1
    exact mem_biUnion.mpr ⟨i.2 % q, mem_rootResidues.mpr ⟨Nat.mod_lt _ hq.pos,
      root_reduce_mod (Nat.dvd_of_mem_primeFactors hqi) (mem_rootResidues.mp hroot).2⟩,
      hmem _ i hi hqi rfl hbad⟩

end PrimeFactors
