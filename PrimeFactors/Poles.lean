import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Card

/-!
# Translation differences of simple-pole coefficients (Lemma 3.3)

For a rational function with at most simple finite poles, let `f x` be
the coefficient of `(T-x)⁻¹`, extended by zero at regular points.
The coefficient at `x` after taking `R(T+v) - R(T)` is `f (x+v) - f x`.
The finite-support argument starts either from abstract coefficients or
from the explicit coefficient formula at simple roots. The identification
of that formula with a rational function's Laurent coefficients, the
resultant factorization, and the exponential sum estimate are separate.
-/

namespace PrimeFactors

variable {K : Type*} [Field K]

/-- The exact nonzero locus, so cancellations can shrink the support. -/
def IsPoleSupport (f : K → K) (s : Finset K) : Prop :=
  ∀ x, x ∈ s ↔ f x ≠ 0

/-- Difference of the coefficients at a fixed point. -/
def residueDiff (f : K → K) (v x : K) : K :=
  f (x + v) - f x

/-- Coefficient formula at simple denominator roots `-u z`.
`r` denotes the distinguished root `θ₁ = a r_paper`, `c` the nonzero
scalar from the numerator, and `dM` the denominator derivative. -/
def simplePoleCoefficient [DecidableEq K] (roots : Finset K)
    (u g dM : K → K) (c D r x : K) : K :=
  if x ∈ roots.image (fun z => -u z) then c * (D * r - g (-x)) / dM x else 0

/-- From `g(u z) = D z` we get injectivity on the roots. Exactly the
distinguished factor disappears in the coefficient formula. -/
theorem initial_pole_support [DecidableEq K] {roots : Finset K}
    {u g dM : K → K} {c D r : K} (hc : c ≠ 0) (hD : D ≠ 0) (hr : r ∈ roots)
    (hg : ∀ z ∈ roots, g (u z) = D * z) (hM : ∀ z ∈ roots, dM (-u z) ≠ 0) :
    IsPoleSupport (simplePoleCoefficient roots u g dM c D r)
      ((roots.erase r).image fun z => -u z) ∧
    ((roots.erase r).image fun z => -u z).card = roots.card - 1 := by
  constructor
  · intro x
    constructor
    · intro hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hne, hzr⟩ := Finset.mem_erase.mp hz
      have hden : -u z ∈ roots.image (fun y => -u y) :=
        Finset.mem_image.mpr ⟨z, hzr, rfl⟩
      rw [simplePoleCoefficient, if_pos hden, neg_neg, hg z hzr]
      exact div_ne_zero (mul_ne_zero hc (sub_ne_zero.mpr fun he =>
        hne (mul_left_cancel₀ hD he.symm))) (hM z hzr)
    · intro hx
      by_cases hden : x ∈ roots.image (fun y => -u y)
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hden
        refine Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨?_, hz⟩, rfl⟩
        intro heq
        subst z
        simp [simplePoleCoefficient, hg r hr] at hx
      · exact (hx (if_neg hden)).elim
  · rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem hr]
    intro a ha b hb h
    have hu : u a = u b := neg_injective h
    apply mul_left_cancel₀ hD
    rw [← hg a (Finset.mem_erase.mp ha).2, ← hg b (Finset.mem_erase.mp hb).2, hu]

private theorem card_with_shift [DecidableEq K] (s : Finset K) (v : K) :
    (s ∪ s.image (fun x => x - v)).card ≤ s.card * 2 := by
  calc
    _ ≤ s.card + (s.image fun y => y - v).card := Finset.card_union_le _ _
    _ ≤ s.card + s.card := Nat.add_le_add_left Finset.card_image_le _
    _ = s.card * 2 := (Nat.mul_two _).symm

/-- The exceptional points come from the original denominator, including
the root cancelled in the rational function. A sublist selects positions
in the list of shifts, so repeated shifts and equal subset sums are allowed. -/
theorem lemma33_exceptional_count (bad : Finset K) (shifts : List K) :
    ∃ t : Finset K, (∀ x, x ∈ t ↔
      ∃ vs : List K, vs.Sublist shifts ∧ x + vs.sum ∈ bad) ∧
      t.card ≤ bad.card * 2 ^ shifts.length := by
  classical
  induction shifts with
  | nil => exact ⟨bad, by simp, by simp⟩
  | cons v vs ih =>
    obtain ⟨s, hs, hc⟩ := ih
    refine ⟨s ∪ s.image (fun y => y - v), ?_, ?_⟩
    · intro x
      rw [Finset.mem_union]
      constructor
      · rintro (hx | hx)
        · obtain ⟨ys, hys, hbad⟩ := (hs x).mp hx
          exact ⟨ys, hys.cons v, hbad⟩
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨ys, hys, hbad⟩ := (hs y).mp hy
          refine ⟨v :: ys, hys.cons₂ v, ?_⟩
          rwa [List.sum_cons, ← add_assoc, sub_add_cancel]
      · rintro ⟨ys, hys, hbad⟩
        rcases List.sublist_cons_iff.mp hys with h | ⟨zs, rfl, hz⟩
        · exact Or.inl ((hs x).mpr ⟨ys, h, hbad⟩)
        · rw [List.sum_cons, ← add_assoc] at hbad
          exact Or.inr (Finset.mem_image.mpr
            ⟨x + v, (hs _).mpr ⟨zs, hz, hbad⟩, add_sub_cancel_right _ _⟩)
    · rw [List.length_cons, pow_succ, ← Nat.mul_assoc]
      exact (card_with_shift s v).trans (Nat.mul_le_mul_right 2 hc)

variable {ℓ : ℕ} [CharP K ℓ]

/-- A shift `aᵢ ℓᵢ` from Lemma 3.3 is nonzero in characteristic `ℓ`. -/
theorem prime_shift_ne_zero {a q : ℕ} (ha : 0 < a) (haℓ : a < ℓ)
    (hq : q.Prime) (hne : ℓ ≠ q) : (a : K) * (q : K) ≠ 0 := by
  apply mul_ne_zero _ (CharP.cast_ne_zero_of_ne_of_prime K hq hne)
  exact fun h => Nat.not_dvd_of_pos_of_lt ha haℓ ((CharP.cast_eq_zero_iff K ℓ a).mp h)

/-- The first `ℓ` points of a translation orbit are distinct. -/
theorem translation_orbit_card [DecidableEq K] (x : K) {v : K} (hv : v ≠ 0) :
    ((Finset.range ℓ).image fun i : ℕ => x + (i : K) * v).card = ℓ := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact CharP.natCast_injOn_Iio K ℓ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    (mul_right_cancel₀ hv (add_left_cancel hij))

/-- The first `ℓ` points cover the whole forward orbit in positive characteristic. -/
theorem mem_translation_orbit [DecidableEq K] (hℓ : 0 < ℓ) (x v y : K) :
    y ∈ (Finset.range ℓ).image (fun i : ℕ => x + (i : K) * v) ↔
      ∃ i : ℕ, x + (i : K) * v = y := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, _, h⟩
    exact ⟨i, h⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i % ℓ, Finset.mem_range.mpr (Nat.mod_lt _ hℓ), ?_⟩
    rw [← CharP.cast_eq_mod K ℓ i]

/-- A nonempty set of fewer than `ℓ` points loses a point under translation. -/
theorem exists_translation_exit {s : Finset K} (hs : s.Nonempty)
    (hsize : s.card < ℓ) {v : K} (hv : v ≠ 0) :
    ∃ x ∈ s, x + v ∉ s := by
  classical
  by_contra h
  obtain ⟨x, hx⟩ := hs
  have hmem (i : ℕ) : x + (i : K) * v ∈ s := by
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact Classical.byContradiction fun hbad => h ⟨_, ih, hbad⟩
  have hsub : ((Finset.range ℓ).image fun i : ℕ => x + (i : K) * v) ⊆ s := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hmem i
  have hle := Finset.card_le_card hsub
  rw [translation_orbit_card (ℓ := ℓ) x hv] at hle
  exact hsize.not_ge hle

/-- One step. A point outside the overlap survives, but points in the
overlap can disappear. We filter the union to obtain the exact support. -/
theorem residueDiff_support {f : K → K} {s : Finset K}
    (hs : IsPoleSupport f s) (hs₀ : s.Nonempty)
    (hsize : s.card < ℓ) {v : K} (hv : v ≠ 0) :
    ∃ t : Finset K, IsPoleSupport (residueDiff f v) t ∧
      t.Nonempty ∧ t.card ≤ s.card * 2 := by
  classical
  let u := s ∪ s.image (fun x => x - v)
  let t := u.filter (fun x => residueDiff f v x ≠ 0)
  have ht : IsPoleSupport (residueDiff f v) t := by
    intro x
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
    apply Finset.mem_union.mpr
    by_cases hx : x ∈ s
    · exact Or.inl hx
    have hf : f x = 0 := by
      by_contra hn
      exact hx ((hs x).mpr hn)
    have hxv : x + v ∈ s := by
      apply (hs (x + v)).mpr
      intro hz
      exact h (by rw [residueDiff, hz, hf, sub_zero])
    exact Or.inr (Finset.mem_image.mpr ⟨x + v, hxv, add_sub_cancel_right _ _⟩)
  obtain ⟨x, hx, hxv⟩ := exists_translation_exit hs₀ hsize hv
  have hf : f (x + v) = 0 := by
    by_contra hn
    exact hxv ((hs (x + v)).mpr hn)
  refine ⟨t, ht, ⟨x, (ht x).mpr ?_⟩, ?_⟩
  · simpa [residueDiff, hf] using (hs x).mp hx
  · exact (Finset.card_filter_le u _).trans (card_with_shift s v)

/-- Iterating any list of nonzero shifts preserves nonempty support and
multiplies its size by at most `2^k`. The shifts may repeat. -/
theorem iterated_residueDiff_support {f : K → K} {s : Finset K}
    (hs : IsPoleSupport f s) (hs₀ : s.Nonempty)
    (shifts : List K) (hne : ∀ v ∈ shifts, v ≠ 0)
    (hsize : s.card * 2 ^ shifts.length < ℓ) :
    ∃ t : Finset K, IsPoleSupport (shifts.foldl residueDiff f) t ∧
      t.Nonempty ∧ t.card ≤ s.card * 2 ^ shifts.length := by
  induction shifts generalizing f s with
  | nil => exact ⟨s, hs, hs₀, by simp⟩
  | cons v vs ih =>
    have hsmall : s.card < ℓ :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) hsize
    obtain ⟨u, hu, hu₀, huc⟩ :=
      residueDiff_support hs hs₀ hsmall (hne v (List.mem_cons_self ..))
    rw [List.length_cons, pow_succ', ← Nat.mul_assoc] at hsize ⊢
    have hbound := Nat.mul_le_mul_right (2 ^ vs.length) huc
    obtain ⟨t, ht, ht₀, htc⟩ := ih hu hu₀
      (fun w hw => hne w (List.mem_cons_of_mem _ hw)) (lt_of_le_of_lt hbound hsize)
    exact ⟨t, ht, ht₀, htc.trans hbound⟩

/-- The numerical conclusion for initial pole count `d - 1`. -/
theorem lemma33_pole_count {d : ℕ} (hd : 2 ≤ d)
    {f : K → K} {s : Finset K} (hs : IsPoleSupport f s) (hc : s.card = d - 1)
    (shifts : List K) (hne : ∀ v ∈ shifts, v ≠ 0)
    (hsize : (d - 1) * 2 ^ shifts.length < ℓ) :
    ∃ t : Finset K, IsPoleSupport (shifts.foldl residueDiff f) t ∧
      1 ≤ t.card ∧ t.card ≤ (d - 1) * 2 ^ shifts.length := by
  have hs₀ : s.Nonempty := Finset.card_pos.mp (by rw [hc]; exact Nat.sub_pos_of_lt hd)
  rw [← hc] at hsize ⊢
  obtain ⟨t, ht, ht₀, htc⟩ := iterated_residueDiff_support hs hs₀ shifts hne hsize
  exact ⟨t, ht, Finset.card_pos.mpr ht₀, htc⟩

/-- Combine the distinguished-root cancellation with arbitrary differencing. -/
theorem lemma33_coefficient_count [DecidableEq K] {roots : Finset K}
    {u g dM : K → K} {c D r : K} (hc : c ≠ 0) (hD : D ≠ 0) (hr : r ∈ roots)
    (hg : ∀ z ∈ roots, g (u z) = D * z) (hM : ∀ z ∈ roots, dM (-u z) ≠ 0)
    (hd : 2 ≤ roots.card) (shifts : List K) (hne : ∀ v ∈ shifts, v ≠ 0)
    (hsize : (roots.card - 1) * 2 ^ shifts.length < ℓ) :
    ∃ t : Finset K, IsPoleSupport
      (shifts.foldl residueDiff (simplePoleCoefficient roots u g dM c D r)) t ∧
      1 ≤ t.card ∧ t.card ≤ (roots.card - 1) * 2 ^ shifts.length := by
  obtain ⟨hs, hcard⟩ := initial_pole_support hc hD hr hg hM
  exact lemma33_pole_count hd hs hcard shifts hne hsize

end PrimeFactors
