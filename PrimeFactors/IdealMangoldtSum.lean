import PrimeFactors.IdealMangoldtBase
import PrimeFactors.IdealLog
import PrimeFactors.IdealFibres

/-! # Ideal prime powers and Dirichlet convolution at a fixed norm -/

noncomputable section
namespace PrimeFactors
open NumberField Ideal Real Finset
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

theorem norm_ge_prime {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)} (hP : P ∈ overPrime K p) :
    p ≤ absNorm P := by
  obtain ⟨h₁,h₂,_⟩ := overPrime_properties K hp hP
  rw [h₂]
  exact Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp h₁) _

private theorem extend_idealMangoldt {m n : ℕ} (hmn : m ≤ n) :
    idealMangoldt K m =
      ∑ p ∈ primeThrough n, ∑ P ∈ overPrime K p, ∑ k ∈ Icc 1 n,
        if absNorm P ^ k = m then log (absNorm P) else 0 := by
  have hsub : primeThrough m ⊆ primeThrough n := by
    intro p hp
    obtain ⟨hpr,hp⟩ := (mem_primeThrough (Nat.cast_nonneg _)).mp hp
    exact (mem_primeThrough (Nat.cast_nonneg _)).mpr ⟨hpr,hp.trans (Nat.cast_le.mpr hmn)⟩
  unfold idealMangoldt
  refine (sum_subset hsub ?_).trans (sum_congr rfl ?_)
  · intro p hp hpm
    have hpr := ((mem_primeThrough (Nat.cast_nonneg _)).mp hp).1
    refine sum_eq_zero fun P hP => sum_eq_zero fun k hk => if_neg ?_
    intro h
    have hle := (norm_ge_prime K hpr hP).trans (Nat.le_self_pow
      (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hk).1) _)
    exact hpm ((mem_primeThrough (Nat.cast_nonneg _)).mpr ⟨hpr,Nat.cast_le.mpr (hle.trans_eq h)⟩)
  · intro p hp
    have hpr := ((mem_primeThrough (Nat.cast_nonneg _)).mp hp).1
    refine sum_congr rfl fun P hP => sum_subset (Icc_subset_Icc le_rfl hmn) ?_
    intro k hk hkm
    refine if_neg fun he => hkm (mem_Icc.mpr ⟨(mem_Icc.mp hk).1, ?_⟩)
    exact Nat.lt_two_pow_self.le.trans
      ((Nat.pow_le_pow_left (hpr.two_le.trans (norm_ge_prime K hpr hP)) _).trans_eq he)

/-- Group a finite sum over norms by the rational prime, the prime ideal
above it, and the exponent. The set of norms can be any subset of [1,n]. -/
theorem idealMangoldt_weighted {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 1 n) (w : ℕ → ℝ) :
    ∑ m ∈ s, idealMangoldt K m * w m =
      ∑ p ∈ primeThrough n, ∑ P ∈ overPrime K p, ∑ k ∈ Icc 1 n,
        if absNorm P ^ k ∈ s then log (absNorm P) * w (absNorm P ^ k) else 0 := by
  rw [sum_congr rfl (fun m hm => congrArg (· * w m)
    (extend_idealMangoldt K (mem_Icc.mp (hs hm)).2))]
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_ite_eq _ _ _

def normSlice (n : ℕ) := (idealBox K n).filter fun I => absNorm I = n

theorem mem_normSlice {n : ℕ} (hn : 0 < n) {I : Ideal (𝓞 K)} :
    I ∈ normSlice K n ↔ absNorm I = n := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_idealBox.mpr ⟨?_,?_⟩,h⟩⟩
  · exact mt absNorm_eq_zero_iff.mpr (h.symm ▸ hn.ne')
  · exact (Nat.cast_le.mpr h.le)

theorem normSlice_card {n : ℕ} (hn : 0 < n) :
    (normSlice K n).card = Nat.card {I : Ideal (𝓞 K) // absNorm I = n} :=
  norm_fibre_card K hn le_rfl

/-- The multiples of J of norm n correspond to all ideals of norm n/N(J). -/
theorem normSlice_multiples {n : ℕ} (hn : 0 < n) {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) :
    ((normSlice K n).filter fun I => J ∣ I).card =
      if absNorm J ∈ n.divisors then (normSlice K (n / absNorm J)).card else 0 := by
  have hpos := Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.mp hJ)
  split
  next h =>
    have hd := (Nat.mem_divisors.mp h).1
    have hq := Nat.div_pos (Nat.le_of_dvd hn hd) hpos
    have hiff (I : Ideal (𝓞 K)) :
        I ∈ normSlice K (n / absNorm J) ↔ J * I ∈ normSlice K n := by
      rw [mem_normSlice K hq, mem_normSlice K hn, map_mul]
      exact ⟨fun hi => hi.symm ▸ Nat.mul_div_cancel' hd,
        fun hi => Nat.eq_of_mul_eq_mul_left hpos (hi.trans (Nat.mul_div_cancel' hd).symm)⟩
    symm
    refine card_bij (fun I _ => J * I) ?_ ?_ ?_
    · exact fun I hI => mem_filter.mpr ⟨(hiff I).mp hI, dvd_mul_right _ _⟩
    · exact fun _ _ _ _ h => mul_left_cancel₀ hJ h
    · intro I hI
      obtain ⟨hI, A, rfl⟩ := mem_filter.mp hI
      exact ⟨A, (hiff A).mpr hI, rfl⟩
  next h =>
    apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem ?_
    intro I hI
    obtain ⟨hI,hd⟩ := mem_filter.mp hI
    exact h (Nat.mem_divisors.mpr ⟨(mem_normSlice K hn).mp hI ▸ map_dvd absNorm hd,hn.ne'⟩)

theorem idealMangoldt_convolution {n : ℕ} (hn : 0 < n) :
    (∑ m ∈ n.divisors, idealMangoldt K m * (normSlice K (n/m)).card) =
      log n * (normSlice K n).card := by
  have hs : n.divisors ⊆ Icc 1 n := fun m hm =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm, Nat.le_of_dvd hn (Nat.mem_divisors.mp hm).1⟩
  have hsum : log n * (normSlice K n).card = ∑ I ∈ normSlice K n, log (absNorm I) := by
    rw [sum_congr rfl (fun I hI => congrArg (fun k : ℕ => log k) ((mem_normSlice K hn).mp hI)),
      sum_const, nsmul_eq_mul, mul_comm]
  rw [idealMangoldt_weighted K hs, hsum]
  have hx : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  conv_rhs =>
    rw [sum_congr (rfl : normSlice K n = normSlice K n)
      (fun I hi => log_ideal_powers hx (L := n) le_rfl
        (show I ∈ idealBox K n from (mem_filter.mp hi).1)), sum_comm,
      sum_biUnion (over_disjoint K hx)]
  refine sum_congr rfl fun p hp => sum_congr rfl fun P hP => ?_
  have hpr := ((over_iff_under ((mem_primeThrough hx).mp hp).1).mp hP).1
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul,
    normSlice_multiples K hn (show P ^ k ≠ ⊥ from pow_ne_zero k hpr.ne_zero), map_pow]
  split <;> simp [mul_comm]

theorem idealMangoldt_le_log_mul (n : ℕ) :
    idealMangoldt K n ≤ log n * (normSlice K n).card := by
  by_cases hn : n = 0
  · simp [hn]
  have hone : (normSlice K 1).card = 1 := by
    rw [normSlice_card K zero_lt_one]
    simp [absNorm_eq_one_iff]
  rw [← idealMangoldt_convolution K (Nat.pos_of_ne_zero hn)]
  have h := single_le_sum (f := fun m : ℕ => idealMangoldt K m * (normSlice K (n/m)).card)
    (fun m _ => mul_nonneg (idealMangoldt_nonneg K m) (Nat.cast_nonneg _))
    (Nat.mem_divisors_self n hn)
  simpa only [Nat.div_self (Nat.pos_of_ne_zero hn), hone, Nat.cast_one, mul_one] using h

end PrimeFactors
