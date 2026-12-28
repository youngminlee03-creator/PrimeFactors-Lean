import PrimeFactors.BWBase
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# A permutation of monic polynomials

The twist is multiplication by 1 − BH modulo B². It adds a correction
of degree below 2 deg B, and replacing H by −H inverts it. For the lower
degrees we divide by the leading coefficient and permute the entire set
of monics below the cutoff. This normalization leaves the root weights
unchanged.
-/

noncomputable section
namespace PrimeFactors
open Polynomial Finset
open scoped Classical

section Twist

variable {K : Type*} [Field K] {B : K[X]}

def bwTwist (B H M : K[X]) : K[X] := M - B * ((M * H) %ₘ B)

theorem bwTwist_inv (hb : B.Monic) (H M : K[X]) :
    bwTwist B (-H) (bwTwist B H M) = M := by
  unfold bwTwist
  rw [mul_neg, neg_modByMonic, sub_mul, mul_assoc B, sub_modByMonic,
    self_mul_modByMonic hb, sub_zero, mul_neg, sub_neg_eq_add, sub_add_cancel]

theorem bwTwist_ne_zero (hb : B.Monic) (H : K[X]) {M : K[X]} (hm : M ≠ 0) :
    bwTwist B H M ≠ 0 := by
  intro h
  have he := bwTwist_inv hb H M
  rw [h] at he
  exact hm (by simpa [bwTwist] using he.symm)

theorem bwTwist_C_mul (B H M : K[X]) (a : K) :
    bwTwist B H (C a * M) = C a * bwTwist B H M := by
  have hmod (N : K[X]) : (C a * N) %ₘ B = C a * (N %ₘ B) := by
    simpa only [smul_eq_C_mul] using (smul_modByMonic (q := B) a N)
  rw [bwTwist, bwTwist, mul_assoc (C a) M, hmod, mul_sub, mul_left_comm B (C a)]

private def monicTwist (B H M : K[X]) : K[X] :=
  C (bwTwist B H M).leadingCoeff⁻¹ * bwTwist B H M

private theorem monicTwist_monic (hb : B.Monic) (H : K[X]) {M : K[X]} (hm : M.Monic) :
    (monicTwist B H M).Monic := by
  rw [monicTwist, mul_comm]
  exact monic_mul_leadingCoeff_inv (bwTwist_ne_zero hb _ hm.ne_zero)

private theorem monicTwist_degree (hb : B.Monic) (H : K[X]) {M : K[X]} (hm : M.Monic) :
    (monicTwist B H M).natDegree = (bwTwist B H M).natDegree :=
  natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr (bwTwist_ne_zero hb H hm.ne_zero)))

private theorem monicTwist_inv (hb : B.Monic) (H : K[X]) {M : K[X]} (hm : M.Monic) :
    monicTwist B (-H) (monicTwist B H M) = M := by
  have hn := leadingCoeff_ne_zero.mpr (bwTwist_ne_zero hb H hm.ne_zero)
  unfold monicTwist
  rw [bwTwist_C_mul, bwTwist_inv hb, leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff,
    mul_one, inv_inv, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hn, C_1, one_mul]

private theorem bwTwist_correction_degree (hb : B.Monic) (hd : 0 < B.natDegree) (H M : K[X]) :
    (B * ((M * H) %ₘ B)).natDegree < 2 * B.natDegree := by
  have hn : B ≠ 1 := by intro h; simp [h] at hd
  rw [two_mul]
  exact natDegree_mul_le.trans_lt (Nat.add_lt_add_left (natDegree_modByMonic_lt _ hb hn) _)

end Twist

variable {p : ℕ} [Fact p.Prime] {B : Polynomial (ZMod p)} {w : BWField p → ℂ}

private theorem bw_cancel_monic (hb : B.Monic) (H : Polynomial (ZMod p)) {c : ℂ}
    (hc : c ≠ 1) (hw : ∀ M : Polynomial (ZMod p), M ≠ 0 →
      bwWeight p w (bwTwist B H M) = c * bwWeight p w M)
    (s : Finset (Polynomial (ZMod p))) (hs : ∀ M ∈ s, M.Monic)
    (hmaps : ∀ M ∈ s, monicTwist B H M ∈ s) :
    ∑ M ∈ s, bwWeight p w M = 0 := by
  have hinj : Set.InjOn (monicTwist B H) ↑s :=
    Set.LeftInvOn.injOn (f₁' := monicTwist B (-H)) (fun M h => monicTwist_inv hb H (hs M h))
  have himage : s.image (monicTwist B H) = s :=
    eq_of_subset_of_card_le (image_subset_iff.mpr hmaps) (card_image_of_injOn hinj).ge
  have ht : c * (∑ M ∈ s, bwWeight p w M) = ∑ M ∈ s, bwWeight p w M := by
    calc
      _ = ∑ M ∈ s, bwWeight p w (monicTwist B H M) := by
        rw [mul_sum]
        refine sum_congr rfl fun M hM => ?_
        have hne := (hs M hM).ne_zero
        have hl := leadingCoeff_ne_zero.mpr (bwTwist_ne_zero hb H hne)
        rw [← hw M hne, monicTwist, bwWeight, bwWeight, aroots_C_mul _ (inv_ne_zero hl)]
      _ = _ := by rw [← sum_image hinj, himage]
  exact Classical.byContradiction fun h => hc ((mul_eq_right₀ h).mp ht)

/-- A nontrivial constant twist annihilates each large coefficient and
the sum of all coefficients below the cutoff. -/
theorem bw_terminate_of_twist (hb : B.Monic) (hd : 0 < B.natDegree)
    (H : Polynomial (ZMod p)) {c : ℂ} (hc : c ≠ 1)
    (hw : ∀ M : Polynomial (ZMod p), M ≠ 0 →
      bwWeight p w (bwTwist B H M) = c * bwWeight p w M) :
    (∀ n, 2 * B.natDegree ≤ n → bwCoeff p w n = 0) ∧
    ∑ i ∈ range (2 * B.natDegree), bwCoeff p w i = 0 := by
  constructor
  · intro n hn
    apply bw_cancel_monic hb H hc hw _ (fun _ h => (mem_bwMonics p |>.mp h).1)
    intro M hM
    obtain ⟨hm,he⟩ := (mem_bwMonics p).mp hM
    have hlt := (bwTwist_correction_degree hb hd H M).trans_le (hn.trans_eq he.symm)
    exact (mem_bwMonics p).mpr ⟨monicTwist_monic hb H hm, (monicTwist_degree hb H hm).trans
      ((natDegree_sub_eq_left_of_natDegree_lt hlt).trans he)⟩
  · let s := range (2 * B.natDegree)
    have hdis : (↑s : Set ℕ).PairwiseDisjoint (bwMonics p) := by
      intro i _ j _ hij
      refine disjoint_left.mpr fun M hi hj => hij ?_
      exact ((mem_bwMonics p).mp hi).2.symm.trans ((mem_bwMonics p).mp hj).2
    have hmem (M : Polynomial (ZMod p)) :
        M ∈ s.biUnion (bwMonics p) ↔ M.Monic ∧ M.natDegree < 2 * B.natDegree := by
      simp only [mem_biUnion, s, mem_range, mem_bwMonics]
      constructor
      · rintro ⟨n, hn, hm, rfl⟩
        exact ⟨hm,hn⟩
      · rintro ⟨hm,hn⟩
        exact ⟨_,hn,hm,rfl⟩
    unfold bwCoeff
    rw [← sum_biUnion hdis]
    apply bw_cancel_monic hb H hc hw _ (fun _ h => ((hmem _).mp h).1)
    intro M hM
    obtain ⟨hm,he⟩ := (hmem M).mp hM
    refine (hmem _).mpr ⟨monicTwist_monic hb H hm,?_⟩
    rw [monicTwist_degree hb H hm]
    exact (natDegree_sub_le _ _).trans_lt (max_lt he (bwTwist_correction_degree hb hd H M))

end PrimeFactors
