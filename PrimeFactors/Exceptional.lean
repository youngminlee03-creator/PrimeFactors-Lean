import PrimeFactors.Construct
import PrimeFactors.BadModuli
import PrimeFactors.LocalScalar

/-! The exceptional scalar estimate applied to the actual rows.
For each prime q dividing Q, all coefficients at the same root of F are
obtained from one reference coefficient by changing Q/q modulo q. -/

noncomputable section
namespace PrimeFactors
open Finset Real
open scoped Classical

def lightIndex (a : Assignment) (d h l : ℕ) (i : RootPair) : Prop :=
  ∀ q ∈ i.1.primeFactors,
    let R := a.row l
    lightWave d q (localV R.b R.j R.m R.G h i q)

def exceptionCoeff (d : ℕ) : ℝ :=
  3 * ((d:ℝ) * scalarCoeff d) * (d:ℝ) ^ width d

theorem exceptionCoeff_nonneg (d : ℕ) : 0 ≤ exceptionCoeff d := by
  have := scalarCoeff_nonneg d
  unfold exceptionCoeff
  positivity

def poleLimit (d : ℕ) : ℕ := (d - 1) * 2 ^ (2 * (d * (d - 1)) + 3)

theorem exceptional_indices {F : Polynomial ℤ} {d h l : ℕ} {X : ℝ} {b : ℕ × ℕ}
    {a : Assignment}
    (hd : 2 ≤ d) (hdeg : F.natDegree = d) (hx : 1 < X) (hl : 3 ≤ Real.log X)
    (hb : b ∈ boxes (samples F d X) X)
    (hlarge : (F.leadingCoeff.natAbs : ℝ) < X ^ lowerExp d)
    (hB : 1 < boxB d X b)
    (hbig : ((max (poleLimit d) F.leadingCoeff.natAbs : ℕ) : ℝ) <
      boxB d X b ^ (0.48 : ℝ))
    (hs : RowSplits a (block (samples F d X) X b) d h l) :
    let r := a.makeRow (block (samples F d X) X b) h l
    (∑ c ∈ r.classes, (((r.indices c).filter fun i => ¬ lightIndex a d h l i).card : ℝ)) ≤
      exceptionCoeff d * boxY d X b / boxB d X b ^ (0.08 : ℝ) := by
  intro r
  let s := block (samples F d X) X b
  let u := a.rightSet s l
  let v := u.filter fun i => ¬ lightIndex a d h l i
  let R := a.row l
  let Bad := fun i q => ¬ lightWave d q (localV R.b R.j R.m R.G h i q)
  have sub : v ⊆ s.image rightRoot := (filter_subset _ _).trans (filter_subset _ _)
  have hY : boxB d X b ^ (1.04 : ℝ) ≤ boxY d X b := by
    have hw : (4:ℝ) ≤ width d := by
      exact_mod_cast (show 4 ≤ width d by
        unfold width
        have := Nat.mul_le_mul hd (show 1 ≤ d - 1 by omega)
        omega)
    refine le_trans ?_ (boxY_lower hd hx hl hb)
    apply rpow_le_rpow_of_exponent_le hB.le
    linarith
  have hc : 0 ≤ (d:ℝ) * scalarCoeff d := mul_nonneg (by positivity) (scalarCoeff_nonneg d)
  have hQ (i : RootPair) (hi : i ∈ v) : (i.1 : ℝ) ≤ 2 * boxY d X b := by
    obtain ⟨x,hx',rfl⟩ := mem_image.mp (sub hi)
    exact (block_coordinate_bounds hd hx hl hx').2.le
  have hcard : (∑ c ∈ r.classes, ((r.indices c).filter fun i => ¬ lightIndex a d h l i).card)
      ≤ v.card := by
    have he (c : ℕ) : ((r.indices c).filter fun i => ¬ lightIndex a d h l i) =
        v.filter (fun i => i.1 % R.b = c) := by
      change ((u.filter (fun i => i.1 % R.b = c)).filter _) = _
      ext i
      simp only [v, mem_filter, and_right_comm]
    simp_rw [he]
    rw [sum_card_fiberwise_eq_card_filter v r.classes (fun i => i.1 % R.b)]
    exact card_filter_le _ _
  rw [← Nat.cast_sum]
  refine (Nat.cast_le.mpr hcard).trans
    (bad_moduli (Bad := Bad) hB hY hc hQ (right_fiber_count hd hdeg hx hl hlarge sub) ?_ ?_)
  · intro q
    by_cases hq : ∃ i ∈ v, q ∈ i.1.primeFactors
    · obtain ⟨i,hi,hqi⟩ := hq
      have hp := Nat.prime_of_mem_primeFactors hqi
      have hmin : max (poleLimit d) F.leadingCoeff.natAbs < q :=
        Nat.cast_lt (α := ℝ) |>.mp (hbig.trans_le
          (((right_root_data hd hdeg hx hl hlarge (sub hi)).2.2.1 q hqi).1))
      have hF : F ≠ 0 := by
        intro he
        rw [he, Polynomial.natDegree_zero] at hdeg
        omega
      refine bad_cofactor_cover (scalarEstimate_proved hd) hp ((max_lt_iff.mp hmin).1)
        ((rho_large_prime hF hp (max_lt_iff.mp hmin).2).trans_eq hdeg) ?_
      intro j hj hqj
      obtain ⟨hsq,_,_,hr,_⟩ := right_root_data hd hdeg hx hl hlarge (sub hj)
      exact ⟨hsq,hr,hs j (mem_filter.mp hj).1 q hqj⟩
    · exact ⟨∅, by rw [card_empty, Nat.cast_zero]; positivity,
        fun i hi hqi _ => (hq ⟨i,hi,hqi⟩).elim⟩
  · intro i hi
    have hnot := (mem_filter.mp hi).2
    unfold lightIndex at hnot
    push Not at hnot
    obtain ⟨q,hq,hn⟩ := hnot
    obtain ⟨h1,h2⟩ := (right_root_data hd hdeg hx hl hlarge (sub hi)).2.2.1 q hq
    exact ⟨q,hq,h1,h2,hn⟩

end PrimeFactors
