import PrimeFactors.BWBase

/-! The auxiliary polynomial cannot vanish identically. At a simple pole,
the orders of the individual terms have distinct mixed-radix expansions. -/
noncomputable section
namespace PrimeFactors.BW
open Polynomial Finset
open scoped Classical

variable {K : Type*} [Field K]

theorem order_pow {P : K[X]} (h : P ≠ 0) (z : K) (k : ℕ) :
    rootMultiplicity z (P^k) = k * rootMultiplicity z P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ h) h), ih, Nat.succ_mul]

theorem order_sum_ne {ι : Type*} [Fintype ι] (x : K) (P : ι → K[X])
    (hp : ∀ i, P i ≠ 0) (hin : Function.Injective (fun i => rootMultiplicity x (P i)))
    {c : ι → K} (hc : ∃ i, c i ≠ 0) : (∑ i, c i • P i) ≠ 0 := by
  let s := univ.filter fun i => c i ≠ 0
  have hn : s.Nonempty := by simpa [s, Finset.Nonempty] using hc
  obtain ⟨i,hi,hmin⟩ := exists_min_image s (fun i => rootMultiplicity x (P i)) hn
  let n := rootMultiplicity x (P i)
  have hdiv : (X - C x) ^ (n+1) ∣ (∑ j ∈ univ.erase i, c j • P j) := by
    refine dvd_sum fun j hj => ?_
    by_cases hj' : c j = 0
    · simp [hj']
    have hle := hmin j (mem_filter.mpr ⟨mem_univ _,hj'⟩)
    have hlt := lt_of_le_of_ne hle (fun he => (mem_erase.mp hj).1 (hin he).symm)
    rw [smul_eq_C_mul]
    exact dvd_mul_of_dvd_right ((le_rootMultiplicity_iff (hp j)).mp hlt) _
  intro he
  rw [← sum_erase_add _ _ (mem_univ i)] at he
  have hnz := mul_ne_zero (C_ne_zero.mpr (mem_filter.mp hi).2) (hp i)
  have hd : (X - C x) ^ (n+1) ∣ C (c i) * P i := by
    rw [← smul_eq_C_mul, eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)]
    exact dvd_neg.mpr hdiv
  have hh := (le_rootMultiplicity_iff hnz).mpr hd
  rw [rootMultiplicity_mul hnz, rootMultiplicity_C, zero_add] at hh
  exact Nat.not_succ_le_self n hh

abbrev Ix (R V p : ℕ) := Fin R × Fin V × Fin p

variable {R V p : ℕ}

def ordIdx (t : Ix R V p) : ℕ := t.1.val + R * (t.2.2.val + p * t.2.1.val)

private theorem digit {a b d e m : ℕ} (ha : a < m) (hb : b < m)
    (h : a + m * d = b + m * e) : a = b ∧ d = e := by
  have hh := congrArg (· % m) h
  dsimp at hh
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb] at hh
  subst b
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)⟩

theorem ordIdx_inj : Function.Injective (ordIdx (R := R) (V := V) (p := p)) := by
  intro t u h
  obtain ⟨h1,h23⟩ := digit t.1.isLt u.1.isLt h
  obtain ⟨h3,h2⟩ := digit t.2.2.isLt u.2.2.isLt h23
  exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))

def term (z : K) (N D : K[X]) (t : Ix R V p) :=
  (X-C z) ^ t.1.val * ((X-C z) ^ (R*p)) ^ t.2.1.val *
    N ^ (p-1-t.2.2.val) * D ^ t.2.2.val

theorem term_sum_ne (z : K) {N D : K[X]} (hn : N.eval z ≠ 0) (hd : D ≠ 0)
    (ho : rootMultiplicity z D = R)
    {c : Ix R V p → K} (hc : ∃ i, c i ≠ 0) : (∑ t, c t • term z N D t) ≠ 0 := by
  have hn' : N ≠ 0 := by intro h; simp [h] at hn
  have hx := X_sub_C_ne_zero z
  have ht (i : Ix R V p) : term z N D i ≠ 0 := by
    unfold term
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx)
      (pow_ne_zero _ (pow_ne_zero _ hx))) (pow_ne_zero _ hn')) (pow_ne_zero _ hd)
  have he (i : Ix R V p) : rootMultiplicity z (term z N D i) = ordIdx i := by
    have h₁ := mul_ne_zero (pow_ne_zero i.1.val hx)
      (pow_ne_zero i.2.1.val (pow_ne_zero (R*p) hx))
    unfold term
    rw [rootMultiplicity_mul (ht i), rootMultiplicity_mul (mul_ne_zero h₁ (pow_ne_zero _ hn')),
      rootMultiplicity_mul h₁, order_pow (pow_ne_zero _ hx),
      rootMultiplicity_X_sub_C_pow, rootMultiplicity_X_sub_C_pow,
      order_pow hn', rootMultiplicity_eq_zero hn, order_pow hd, ho, ordIdx]
    ring
  apply order_sum_ne z _ ht _ hc
  exact fun i j h => ordIdx_inj ((he i).symm.trans (h.trans (he j)))


theorem term_deg (z : K) {N D : K[X]} {d : ℕ} (hn : N.natDegree ≤ R*d)
    (hd : D.natDegree ≤ R*d) (t : Ix R V p) :
    (term z N D t).natDegree ≤ R + R*p*V + p * (R*d) := by
  unfold term
  refine natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl).trans ?_)
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hh := Nat.add_le_add (Nat.mul_le_mul_left (p-1-t.2.2.val) hn)
    (Nat.mul_le_mul_left t.2.2.val hd)
  rw [← Nat.add_mul] at hh
  have hk := hh.trans (Nat.mul_le_mul_right _ (show p-1-t.2.2.val+t.2.2.val ≤ p by omega))
  rw [add_assoc (_ + _) _ _, mul_comm t.2.1.val]
  exact Nat.add_le_add (Nat.add_le_add t.1.isLt.le (Nat.mul_le_mul_left _ t.2.1.isLt.le)) hk

theorem count_order {s : Finset K} {U : K[X]} (hne : U ≠ 0) {M : ℕ} (hm : 0 < M)
    (h : ∀ x ∈ s, (X-C x)^M ∣ U) : s.card * M ≤ U.natDegree := by
  have hs : s ⊆ U.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hne, ← dvd_iff_isRoot]
    exact (dvd_pow_self _ hm.ne').trans (h x hx)
  calc
    _ = ∑ _x ∈ s, M := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ s, U.roots.count x := sum_le_sum fun x hx => by
      rw [count_roots]
      exact (le_rootMultiplicity_iff hne).mpr (h x hx)
    _ ≤ ∑ x ∈ U.roots.toFinset, U.roots.count x := sum_le_sum_of_subset hs
    _ ≤ _ := by rw [Multiset.toFinset_sum_count_eq]; exact card_roots' _

end PrimeFactors.BW
