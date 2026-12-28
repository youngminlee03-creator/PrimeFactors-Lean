import PrimeFactors.Lifting
import Mathlib.Algebra.Field.ZMod

/-!
# Local root counts

The Chinese remainder theorem gives a bijection of finite root sets,
hence multiplicativity. Reduction into the prime field bounds the number
of roots by the degree whenever the leading coefficient remains nonzero.
-/

noncomputable section
namespace PrimeFactors
open Polynomial Finset

/-- The standard representatives of the roots in the manuscript. -/
def rootResidues (F : Polynomial ℤ) (m : ℕ) : Finset ℕ :=
  (range m).filter fun x : ℕ => (m : ℤ) ∣ F.eval (x : ℤ)

theorem mem_rootResidues {F : Polynomial ℤ} {m x : ℕ} :
    x ∈ rootResidues F m ↔ x < m ∧ (m : ℤ) ∣ F.eval (x : ℤ) := by
  rw [rootResidues, mem_filter, mem_range]

theorem card_rootResidues (F : Polynomial ℤ) (m : ℕ) :
    (rootResidues F m).card = rho F m := rfl

/-- The actual CRT bijection, including the representatives in [0,mn). -/
theorem root_crt_bij (F : Polynomial ℤ) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    Set.BijOn (fun x : ℕ => (x % m, x % n)) (rootResidues F (m * n))
      ↑(rootResidues F m ×ˢ rootResidues F n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hr := (mem_rootResidues.mp hx).2
    exact mem_product.mpr
      ⟨mem_rootResidues.mpr ⟨Nat.mod_lt _ hm, root_reduce_mod (dvd_mul_right m n) hr⟩,
       mem_rootResidues.mpr ⟨Nat.mod_lt _ hn, root_reduce_mod (dvd_mul_left n m) hr⟩⟩
  · intro x hx y hy hxy
    have he : x ≡ y [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨congrArg Prod.fst hxy, congrArg Prod.snd hxy⟩
    exact he.eq_of_lt_of_lt (mem_rootResidues.mp hx).1 (mem_rootResidues.mp hy).1
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨halt, har⟩ := mem_rootResidues.mp ha
    obtain ⟨hblt, hbr⟩ := mem_rootResidues.mp hb
    let x := Nat.chineseRemainder hcop a b
    have hroot (q r : ℕ) (hr : (q : ℤ) ∣ F.eval (r : ℤ)) (h : x.val ≡ r [MOD q]) :
        q ∣ (F.eval (x.val : ℤ)).natAbs :=
      Int.natCast_dvd.mp ((dvd_sub_right hr).mp
        ((Nat.modEq_iff_dvd.mp h).trans (sub_dvd_eval_sub _ _ F)))
    refine ⟨x.val, mem_rootResidues.mpr ⟨Nat.chineseRemainder_lt_mul hcop a b hm.ne' hn.ne',
      Int.natCast_dvd.mpr (hcop.mul_dvd_of_dvd_of_dvd (hroot m a har x.property.1)
        (hroot n b hbr x.property.2))⟩, ?_⟩
    have ha' : x.val % m = a % m := x.property.1
    have hb' : x.val % n = b % n := x.property.2
    exact Prod.ext (ha'.trans (Nat.mod_eq_of_lt halt)) (hb'.trans (Nat.mod_eq_of_lt hblt))

theorem rho_mul (F : Polynomial ℤ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) : rho F (m * n) = rho F m * rho F n := by
  have h := root_crt_bij F m n hm hn hcop
  rw [← card_rootResidues, ← card_rootResidues, ← card_rootResidues, ← card_product]
  exact Finset.card_nbij _ h.mapsTo h.injOn h.surjOn

@[simp] theorem rho_one (F : Polynomial ℤ) : rho F 1 = 1 := by
  simp [rho]

/-- Squarefree moduli are represented by unordered sets of distinct primes. -/
theorem rho_prod (F : Polynomial ℤ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    rho F (∏ p ∈ s, p) = ∏ p ∈ s, rho F p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (ht q hq)).mpr fun he => hps (he.symm ▸ hq)
    rw [prod_insert hps, prod_insert hps, rho_mul F _ _ hp.pos (prod_pos fun q hq =>
      (ht q hq).pos) hc, ih ht]

theorem rootWeight_prod (F : Polynomial ℤ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    rootWeight F (∏ p ∈ s, p) = ∏ p ∈ s, rootWeight F p := by
  simp only [rootWeight, rho_prod F s hs, Nat.cast_prod, Finset.prod_div_distrib]

theorem rootWeight_mul (F : Polynomial ℤ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) :
    rootWeight F (m * n) = rootWeight F m * rootWeight F n := by
  rw [rootWeight, rootWeight, rootWeight, rho_mul F m n hm hn hcop,
    Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

/-- Bound the root count by the degree over the prime field. -/
theorem rho_prime (F : Polynomial ℤ) {p : ℕ} (hp : p.Prime)
    (hcoeff : ¬ (p : ℤ) ∣ F.leadingCoeff) : rho F p ≤ F.natDegree := by
  letI : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  have hf : F.map f ≠ 0 := by
    intro hz
    have hzero := congrArg (fun P : Polynomial (ZMod p) => P.coeff F.natDegree) hz
    simp only [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at hzero
    exact hcoeff ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero)
  apply le_trans _ ((Multiset.toFinset_card_le (F.map f).roots).trans
    ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
  rw [← card_rootResidues]
  apply Finset.card_le_card_of_injOn (fun x : ℕ => (x : ZMod p))
  · intro x hx
    have hr := (mem_rootResidues.mp hx).2
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot.def]
    change (F.map f).eval (x : ZMod p) = 0
    have he : f (x : ℤ) = (x : ZMod p) := map_natCast f x
    rw [← he, ← Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_at_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hr
  · intro x hx y hy he
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).eq_of_lt_of_lt
      (mem_rootResidues.mp hx).1 (mem_rootResidues.mp hy).1

theorem rho_large_prime {F : Polynomial ℤ} (hF : F ≠ 0) {p : ℕ} (hp : p.Prime)
    (hlarge : F.leadingCoeff.natAbs < p) : rho F p ≤ F.natDegree := by
  apply rho_prime F hp
  rw [Int.natCast_dvd]
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hF)) hlarge

/-- This gives the bounds for both Q and pQ once all prime factors
are larger than the absolute leading coefficient. -/
theorem rho_prod_le {F : Polynomial ℤ} (hF : F ≠ 0) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (hlarge : ∀ p ∈ s, F.leadingCoeff.natAbs < p) :
    rho F (∏ p ∈ s, p) ≤ F.natDegree ^ s.card := by
  rw [rho_prod F s hs, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun p hp => rho_large_prime hF (hs p hp) (hlarge p hp))

/-- The uniform bound on roots of prime powers used after (FQ). -/
theorem rho_prime_power_bounded (F : Polynomial ℤ)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ))) :
    ∃ B : ℝ, 0 < B ∧ ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → (rho F (p ^ k) : ℝ) ≤ B := by
  obtain ⟨A, hA, ha⟩ := root_lifting F hirr
  have hF : F ≠ 0 := fun hz => hirr.ne_zero (by rw [hz, Polynomial.map_zero])
  let T := max F.natDegree F.leadingCoeff.natAbs
  have ht : 0 < T := lt_of_lt_of_le
    (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hF)) (le_max_right _ _)
  refine ⟨A * T, mul_pos hA (Nat.cast_pos.mpr ht), ?_⟩
  intro p hp k hk
  refine (ha p hp k hk).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hA.le)
  rcases lt_or_ge F.leadingCoeff.natAbs p with hlarge | hsmall
  · exact (rho_large_prime hF hp hlarge).trans (le_max_left _ _)
  · have htriv : rho F p ≤ p := by
      simpa only [Finset.card_range] using Finset.card_filter_le (range p)
        (fun x : ℕ => (p : ℤ) ∣ F.eval (x : ℤ))
    exact htriv.trans (hsmall.trans (le_max_right _ _))

end PrimeFactors
