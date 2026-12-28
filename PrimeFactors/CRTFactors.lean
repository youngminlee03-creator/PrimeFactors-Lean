import PrimeFactors.ModWave
import PrimeFactors.Assembly
import Mathlib.Data.Nat.Squarefree

/-!
# CRT factorization of the row weights

Keep the shared primes of two moduli as separate factors in the list of periods.
Only the distinguished prime has to be absent from all these periods.
-/

noncomputable section
namespace PrimeFactors
open Finset
open scoped ComplexConjugate

theorem modWave_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) (a b : ℤ) :
    modWave (m * n) a b = modWave m (↑n * a) b * modWave n (↑m * a) b := by
  by_cases h : IsCoprime a ((m * n : ℕ) : ℤ)
  · have h' : IsCoprime a ((m : ℤ) * n) := by simpa only [Nat.cast_mul] using h
    have hm' := hc.isCoprime.symm.mul_left h'.of_mul_right_left
    have hn' := hc.isCoprime.mul_left h'.of_mul_right_right
    obtain ⟨x,hx⟩ := modWave_solution hm' b
    obtain ⟨y,hy⟩ := modWave_solution hn' b
    have hv : (x * n + y * m) * a ≡ b [ZMOD ((m * n : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd, Nat.cast_mul]
      apply hc.isCoprime.mul_dvd
      · obtain ⟨z,hz⟩ := hx.dvd
        refine ⟨z - y * a, ?_⟩
        rw [mul_sub, ← hz]
        ring
      · obtain ⟨z,hz⟩ := hy.dvd
        refine ⟨z - x * a, ?_⟩
        rw [mul_sub, ← hz]
        ring
    rw [modWave_eq (Nat.mul_pos hm hn) h hv, modWave_eq hm hm' hx, modWave_eq hn hn' hy]
    have hv' : (((x * n + y * m : ℤ) : ℝ) / (↑(m * n : ℕ) : ℝ)) =
        (x : ℝ) / m + (y : ℝ) / n := by
      push_cast
      field_simp
    rw [hv', phase, phase, phase, ← Complex.exp_add]
    push_cast
    ring_nf
  · rw [modWave_zero h]
    by_cases hx : IsCoprime ((n : ℤ) * a) (m : ℤ)
    · have hy : ¬ IsCoprime ((m : ℤ) * a) (n : ℤ) := by
        intro hy
        apply h
        rw [Nat.cast_mul]
        exact hx.of_mul_left_right.mul_right hy.of_mul_left_right
      rw [modWave_zero hy, mul_zero]
    · rw [modWave_zero hx, zero_mul]

private theorem modWave_prod (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) (a b : ℤ) :
    modWave (∏ q ∈ s, q) a b =
      ∏ q ∈ s, modWave q (((∏ r ∈ s, r) / q : ℕ) * a) b := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    rw [prod_empty, prod_empty,
      modWave_eq (v := 0) (by decide) (by simp [isCoprime_one_right]) (Int.modEq_iff_dvd.mpr (by simp))]
    simp [phase]
  | @insert q s hq ih =>
    have hp := hs q (mem_insert_self _ _)
    have hs' : ∀ r ∈ s, Nat.Prime r := fun r hr => hs r (mem_insert_of_mem hr)
    have hc : q.Coprime (∏ r ∈ s, r) := by
      apply Nat.Coprime.prod_right
      intro r hr
      exact (Nat.coprime_primes hp (hs' r hr)).mpr (fun e => hq (e ▸ hr))
    have hpos : 0 < ∏ r ∈ s, r := prod_pos fun r hr => (hs' r hr).pos
    simp only [prod_insert hq, Nat.mul_div_cancel_left _ hp.pos]
    rw [modWave_mul hp.pos hpos hc, ih hs']
    congr 1
    apply prod_congr rfl
    intro r hr
    have hd : r ∣ ∏ r ∈ s, r := dvd_prod_of_mem (fun x => x) hr
    rw [Nat.mul_div_assoc _ hd, Nat.cast_mul, mul_assoc, mul_left_comm (q : ℤ)]

theorem modWave_primeFactors {Q : ℕ} (hQ : Squarefree Q) (a n : ℤ) :
    modWave Q a n = ∏ q ∈ Q.primeFactors, modWave q ((Q / q : ℕ) * a) n := by
  simpa only [Nat.prod_primeFactors_of_squarefree hQ] using
    modWave_prod Q.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h) a n

def localV (b j : ℤ) (m G : ℤ → ℤ) (h : ℕ) (i : ℕ × ℕ) (q : ℕ) (t : ℤ) : ℂ :=
  modWave q ((i.1 / q : ℕ) * b * m t) ((h : ℤ) * j * (b * i.2 - G t))

theorem rowV_prod (b j : ℤ) (m G : ℤ → ℤ) (h : ℕ) {i : ℕ × ℕ}
    (hQ : Squarefree i.1) (t : ℤ) :
    rowV b j m G h i t = ∏ q ∈ i.1.primeFactors, localV b j m G h i q t := by
  simp only [rowV, modWave_primeFactors hQ, localV, mul_assoc]

/-- For equal-width squarefree moduli, inequality gives a prime occurring only
on the left. -/
theorem exclusive_prime {Q Q' : ℕ} (hQ : Squarefree Q) (hQ' : Squarefree Q')
    (hcard : Q.primeFactors.card = Q'.primeFactors.card) (hneq : Q ≠ Q') :
    ∃ p ∈ Q.primeFactors, p ∉ Q'.primeFactors := by
  by_contra! hall
  have hs : Q.primeFactors ⊆ Q'.primeFactors := fun _ hp => hall _ hp
  have he := eq_of_subset_of_card_le hs hcard.ge
  exact hneq (by
    calc
      Q = ∏ p ∈ Q.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hQ).symm
      _ = ∏ p ∈ Q'.primeFactors, p := by rw [he]
      _ = Q' := Nat.prod_primeFactors_of_squarefree hQ')

/-- The only local algebraic input needed here is the splitting description
for a single prime of either row weight. -/
theorem rationalData_rowV {d : ℕ} {B : ℝ} {b j : ℤ} {m G : ℤ → ℤ} {h : ℕ}
    {i i' : ℕ × ℕ} (hne : i.1 ≠ i'.1)
    (hs : Squarefree i.1) (hs' : Squarefree i'.1)
    (hc : i.1.primeFactors.card = width d) (hc' : i'.1.primeFactors.card = width d)
    (hb : ∀ q ∈ i.1.primeFactors, B ^ (0.48 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ B ^ (0.52 : ℝ))
    (hb' : ∀ q ∈ i'.1.primeFactors, B ^ (0.48 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ B ^ (0.52 : ℝ))
    (hw : ∀ q ∈ i.1.primeFactors, SplitFactor q d (localV b j m G h i q))
    (hw' : ∀ q ∈ i'.1.primeFactors, SplitFactor q d (localV b j m G h i' q)) :
    RationalData d B (fun t => rowV b j m G h i t * conj (rowV b j m G h i' t)) := by
  obtain ⟨p,hp,hp'⟩ := exclusive_prime hs hs' (hc.trans hc'.symm) hne
  let f : ℕ → PeriodFactor := fun q => (q, localV b j m G h i q)
  let g : ℕ → PeriodFactor := fun q => (q, fun t => conj (localV b j m G h i' q t))
  let P := (i.1.primeFactors.erase p).toList.map f ++ i'.1.primeFactors.toList.map g
  refine ⟨p,P,localV b j m G h i p,?_,?_,(hb p hp).1,(hb p hp).2,?_,
    Nat.prime_of_mem_primeFactors hp,?_,hw p hp⟩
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
    rcases he with ⟨q,⟨_,hq⟩,rfl⟩ | ⟨q,hq,rfl⟩
    · exact ⟨(hb q hq).2,splitFactor_bounds (hw q hq)⟩
    · obtain ⟨hbound,hper⟩ := splitFactor_bounds (hw' q hq)
      refine ⟨(hb' q hq).2,?_,?_⟩
      · intro t
        simp only [g, Complex.norm_conj]
        exact hbound t
      · intro t
        exact congrArg (fun z : ℂ => conj z) (hper t)
  · intro q hq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
    simp only [P, List.mem_append, List.mem_map, mem_toList, mem_erase] at he
    rcases he with ⟨r,⟨hne',hr⟩,rfl⟩ | ⟨r,hr,rfl⟩
    · exact ⟨Nat.prime_of_mem_primeFactors hr, Ne.symm hne'⟩
    · exact ⟨Nat.prime_of_mem_primeFactors hr, fun e => hp' (e.symm ▸ hr)⟩

end PrimeFactors
