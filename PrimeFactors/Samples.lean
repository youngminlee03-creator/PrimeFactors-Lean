import PrimeFactors.Mean
import PrimeFactors.PeriodCount
import Mathlib.Data.Nat.Squarefree

/-! The sample space for the discrepancy argument of Proposition 2.1.
A sample consists of a prime p, an unordered set of prime factors of Q,
and a root in the standard representatives modulo pQ. -/

noncomputable section
namespace PrimeFactors
open Finset

def tuples (d : ℕ) (X : ℝ) : Finset (ℕ × Finset ℕ) :=
  primeBand (2 * d * lowerExp d) (2 * d * upperExp d) X ×ˢ
    (primeBand (lowerExp d) (upperExp d) X).powersetCard (width d)

def modulus (a : ℕ × Finset ℕ) : ℕ := a.1 * ∏ p ∈ a.2, p

def samples (F : Polynomial ℤ) (d : ℕ) (X : ℝ) : Finset (Σ _ : ℕ × Finset ℕ, ℕ) :=
  (tuples d X).sigma fun a =>
    (range (modulus a)).filter fun r : ℕ => (modulus a : ℤ) ∣ F.eval (r : ℤ)

theorem mem_tuples {a : ℕ × Finset ℕ} {d : ℕ} {X : ℝ} :
    a ∈ tuples d X ↔
      (a.1.Prime ∧ X ^ (2 * d * lowerExp d) ≤ (a.1 : ℝ) ∧
        (a.1 : ℝ) < X ^ (2 * d * upperExp d)) ∧
      (∀ q ∈ a.2, q.Prime ∧ X ^ lowerExp d ≤ (q : ℝ) ∧ (q : ℝ) < X ^ upperExp d) ∧
      a.2.card = width d := by
  simp only [tuples, mem_product, mem_primeBand, mem_powersetCard, subset_iff]

theorem modulus_pos {a : ℕ × Finset ℕ} {d : ℕ} {X : ℝ} (ha : a ∈ tuples d X) :
    0 < modulus a := by
  obtain ⟨⟨hp, _⟩, hs, _⟩ := mem_tuples.mp ha
  exact mul_pos hp.pos (prod_pos fun q h => (hs q h).1.pos)

/-- Equation (2.2) follows by adding the exponents of all the prime factors. -/
theorem modulus_size {a : ℕ × Finset ℕ} {d : ℕ} {X : ℝ}
    (hd : 2 ≤ d) (hx : 1 < X) (ha : a ∈ tuples d X) :
    X ^ (1 + delta d) ≤ (modulus a : ℝ) ∧ (modulus a : ℝ) < X ^ (1 + 2 * delta d) := by
  have hx0 := zero_lt_one.trans hx
  obtain ⟨⟨hp, hlo, hhi⟩, hs, hc⟩ := mem_tuples.mp ha
  have he (t r : ℝ) (hr : r = t / scale d) :
      X ^ (2 * d * r) * (∏ _q ∈ a.2, X ^ r) = X ^ t := by
    rw [prod_const, hc, ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
    congr 1
    rw [show 2 * d * r + r * width d = ((width d : ℝ) + 2 * d) * r by ring,
      width_scale hd, hr, mul_div_cancel₀ _ (scale_pos_cast d).ne']
  rw [modulus, Nat.cast_mul, Nat.cast_prod, ← he _ (lowerExp d) rfl, ← he _ (upperExp d) rfl]
  constructor
  · apply mul_le_mul hlo _ (prod_nonneg fun _ _ => Real.rpow_nonneg hx0.le _) (Nat.cast_nonneg _)
    exact prod_le_prod (fun _ _ => Real.rpow_nonneg hx0.le _) (fun q h => (hs q h).2.1)
  · have hpr : 0 < ∏ q ∈ a.2, (q : ℝ) :=
      prod_pos fun q h => Nat.cast_pos.mpr (hs q h).1.pos
    apply (mul_lt_mul_of_pos_right hhi hpr).trans_le
    exact mul_le_mul_of_nonneg_left
      (prod_le_prod (fun q _ => Nat.cast_nonneg q) (fun q h => (hs q h).2.2.le))
      (Real.rpow_nonneg hx0.le _)

theorem modulus_le_sq {a : ℕ × Finset ℕ} {d : ℕ} {X : ℝ}
    (hd : 2 ≤ d) (hx : 1 < X) (ha : a ∈ tuples d X) :
    (modulus a : ℝ) ≤ X ^ 2 := by
  have hden : 2 ≤ denom d := by
    have hs : 1 ≤ (scale d : ℝ) := Nat.one_le_cast.mpr (scale_pos d)
    have hw : 1 ≤ (4 : ℝ) ^ width d := one_le_pow₀ (by norm_num)
    unfold denom
    nlinarith
  have hδ : delta d ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hden
  refine (modulus_size hd hx ha).2.le.trans ?_
  rw [← Real.rpow_natCast X 2]
  exact Real.rpow_le_rpow_of_exponent_le hx.le (by push_cast; linarith)

/-- Both coordinates p and Q lie in the range used for the rectangle partition. -/
theorem tuple_bounds {a : ℕ × Finset ℕ} {d : ℕ} {X : ℝ}
    (hd : 2 ≤ d) (hx : 1 < X) (ha : a ∈ tuples d X) :
    (1 ≤ (a.1 : ℝ) ∧ (a.1 : ℝ) ≤ X ^ 2) ∧
    (1 ≤ ((∏ p ∈ a.2, p : ℕ) : ℝ) ∧ ((∏ p ∈ a.2, p : ℕ) : ℝ) ≤ X ^ 2) := by
  have hm := modulus_le_sq hd hx ha
  have hpos := modulus_pos ha
  obtain ⟨⟨hp, _⟩, hs, _⟩ := mem_tuples.mp ha
  have hQ : 0 < ∏ p ∈ a.2, p := prod_pos fun p h => (hs p h).1.pos
  exact ⟨⟨Nat.one_le_cast.mpr hp.pos, le_trans (Nat.cast_le.mpr
    (Nat.le_of_dvd hpos (dvd_mul_right _ _))) hm⟩, ⟨Nat.one_le_cast.mpr hQ,
    le_trans (Nat.cast_le.mpr (Nat.le_of_dvd hpos (dvd_mul_left _ _))) hm⟩⟩

open Filter in
theorem eventually_modulus_gt {d : ℕ} (hd : 2 ≤ d) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ a ∈ tuples d X, C * X < (modulus a : ℝ) := by
  filter_upwards [(tendsto_rpow_atTop (delta_pos d)).eventually (eventually_gt_atTop C),
    eventually_gt_atTop (1 : ℝ)] with X h hx
  intro a ha
  have hx0 := zero_lt_one.trans hx
  refine lt_of_lt_of_le ?_ (modulus_size hd hx ha).1
  rw [Real.rpow_add hx0, Real.rpow_one, mul_comm]
  exact mul_lt_mul_of_pos_left h hx0

private def asPair (a : ℕ × Finset ℕ) : ℕ × ℕ := (a.1, ∏ q ∈ a.2, q)

/-- Passing from the unordered prime factors of Q to Q itself does not
identify two distinct tuples, by uniqueness of prime factorization. -/
private theorem pairs_card_eq {d m : ℕ} {X : ℝ} (hm : 0 < m) :
    (pairs d X m).card = ((tuples d X).filter fun a => modulus a ∣ m).card := by
  let T := (tuples d X).filter fun a => modulus a ∣ m
  have he : pairs d X m = T.image asPair := by
    ext b
    rw [mem_pairs hm, mem_image]
    constructor
    · rintro ⟨hdvd, hp, hlo, hhi, s, hc, hprod, hs⟩
      refine ⟨(b.1, s), mem_filter.mpr ⟨mem_tuples.mpr ⟨⟨hp, hlo, hhi⟩, hs, hc⟩, ?_⟩,
        Prod.ext rfl hprod⟩
      change b.1 * (∏ q ∈ s, q) ∣ m
      rw [hprod]
      exact hdvd
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨ha, hdvd⟩ := mem_filter.mp ha
      obtain ⟨⟨hp, hlo, hhi⟩, hs, hc⟩ := mem_tuples.mp ha
      exact ⟨hdvd, hp, hlo, hhi, a.2, hc, rfl, hs⟩
  have recover (a : ℕ × Finset ℕ) (ha : a ∈ T) : (asPair a).2.primeFactors = a.2 :=
    Nat.primeFactors_prod (fun p h => ((mem_tuples.mp (mem_filter.mp ha).1).2.1 p h).1)
  have hinj : Set.InjOn asPair T := by
    intro a ha b hb hab
    exact Prod.ext (congrArg (fun c : ℕ × ℕ => c.1) hab)
      ((recover a ha).symm.trans ((congrArg (fun c : ℕ × ℕ => c.2.primeFactors) hab).trans
        (recover b hb)))
  rw [he, card_image_of_injOn hinj]

/-- Every integer in the window is its own standard representative when pQ > 2X. -/
theorem count_as_samples {F : Polynomial ℤ} {d : ℕ} {X : ℝ} (_hd : 2 ≤ d) (hx : 1 < X)
    (hne : ∀ n ∈ window X, 0 < value F n) (hm : ∀ a ∈ tuples d X, 2 * X < (modulus a : ℝ)) :
    normalizedCount F d X =
      (((samples F d X).filter fun i => X < (i.2 : ℝ) ∧ (i.2 : ℝ) ≤ 2*X).card : ℝ) / X := by
  unfold normalizedCount
  refine congrArg (fun z : ℝ => z / X) ?_
  calc
    _ = ∑ n ∈ window X, ∑ a ∈ tuples d X, if modulus a ∣ value F n then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [sum_boole, pairs_card_eq (hne n hn)]
    _ = _ := by
      rw [sum_comm, ← sum_boole, samples, sum_sigma]
      refine sum_congr rfl fun a ha => ?_
      rw [sum_boole, sum_boole]
      apply congrArg Nat.cast
      apply congrArg Finset.card
      ext n
      simp only [mem_filter, mem_window (zero_lt_one.trans hx).le, dvd_value, mem_range]
      exact ⟨fun h => ⟨⟨Nat.cast_lt.mp (h.1.2.trans_lt (hm a ha)), h.2⟩, h.1⟩,
        fun h => ⟨h.2, h.1.2⟩⟩

private theorem weight_insert {F : Polynomial ℤ}
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → rho F (m*n) = rho F m * rho F n)
    {p : ℕ} {s : Finset ℕ} (hp : p.Prime) (hs : ∀ q ∈ s, q.Prime) (hn : p ∉ s) :
    rootWeight F (p * ∏ q ∈ s, q) = rootWeight F p * rootWeight F (∏ q ∈ s, q) := by
  have hpos : 0 < ∏ q ∈ s, q := prod_pos fun q h => (hs q h).pos
  have hcop : p.Coprime (∏ q ∈ s, q) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, h, hpos.ne'⟩
    rw [Nat.primeFactors_prod hs] at hmem
    exact hn hmem
  rw [rootWeight, rootWeight, rootWeight, hmul p _ hp.pos hpos hcop, Nat.cast_mul,
    Nat.cast_mul, div_mul_div_comm]

private theorem weight_product {F : Polynomial ℤ}
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → rho F (m*n) = rho F m * rho F n)
    {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) :
    rootWeight F (∏ q ∈ s, q) = ∏ q ∈ s, rootWeight F q := by
  induction s using Finset.induction_on with
  | empty => simp [rootWeight, rho, range_one]
  | @insert p s hn ih =>
    have hs' (q : ℕ) (h : q ∈ s) := hs q (mem_insert_of_mem h)
    rw [prod_insert hn, prod_insert hn, weight_insert hmul (hs p (mem_insert_self ..)) hs' hn,
      ih hs']

/-- The expected mass counts each sample with the reciprocal of its modulus. -/
theorem mass_as_samples {F : Polynomial ℤ} {d : ℕ} {X : ℝ} (hd : 2 ≤ d) (hx : 1 < X)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → rho F (m*n) = rho F m * rho F n) :
    localMass F d X = ∑ i ∈ samples F d X, 1 / (modulus i.1 : ℝ) := by
  calc
    _ = ∑ a ∈ tuples d X, rootWeight F a.1 * (∏ q ∈ a.2, rootWeight F q) := by
      rw [localMass, elementary, tuples, sum_product, sum_mul]
      simp_rw [mul_sum]
    _ = ∑ a ∈ tuples d X, rootWeight F (modulus a) := by
      refine sum_congr rfl fun a ha => ?_
      obtain ⟨⟨hp, hlo, _⟩, hs, _⟩ := mem_tuples.mp ha
      have hprime (q : ℕ) (h : q ∈ a.2) := (hs q h).1
      have hn : a.1 ∉ a.2 := by
        intro h
        have hgap := (range_bounds hd hx).2.2.1
        exact not_lt_of_ge (hgap.trans hlo) (hs a.1 h).2.2
      rw [modulus, weight_insert hmul hp hprime hn, weight_product hmul hprime]
    _ = _ := by
      rw [samples, sum_sigma]
      refine sum_congr rfl fun a _ => ?_
      dsimp only
      rw [sum_const, nsmul_eq_mul, rootWeight, rho, ← mul_div_assoc, mul_one]

end PrimeFactors
end
