import PrimeFactors.BoxCard
import PrimeFactors.BoxFloor

/-! The set of roots in a block is a Cartesian product in CRT coordinates. -/
noncomputable section
namespace PrimeFactors
open Real Finset

abbrev RootPair := ℕ × ℕ
def leftRoot (i : Sample) : RootPair := (i.1.1, i.2 % i.1.1)
def rightMod (i : Sample) : ℕ := ∏ q ∈ i.1.2, q
def rightRoot (i : Sample) : RootPair := (rightMod i, i.2 % rightMod i)

variable {F : Polynomial ℤ} {d : ℕ} {X : ℝ} {b : ℕ × ℕ} {i : Sample}

theorem sample_crt (hd : 2 ≤ d) (hx : 1 < X) (hi : i ∈ samples F d X) :
    i.1.1.Prime ∧ 0 < rightMod i ∧ i.1.1.Coprime (rightMod i) ∧
    (leftRoot i).2 ∈ rootResidues F i.1.1 ∧ (rightRoot i).2 ∈ rootResidues F (rightMod i) := by
  obtain ⟨⟨hp,hlo,_⟩,hs,_⟩ := mem_tuples.mp (mem_sample_tuple hi)
  have hQ : 0 < rightMod i := prod_pos fun q hq => (hs q hq).1.pos
  have hcop : i.1.1.Coprime (rightMod i) := by
    refine Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hs q hq).1).mpr ?_
    have h := (hs q hq).2.2.trans_le ((range_bounds hd hx).2.2.1.trans hlo)
    exact (Nat.cast_lt.mp h).ne'
  exact ⟨hp,hQ,hcop,mem_product.mp ((root_crt_bij F _ _ hp.pos hQ hcop).mapsTo
    (mem_sigma.mp hi).2)⟩

theorem root_product_inj (hd : 2 ≤ d) (hx : 1 < X) :
    Set.InjOn (fun i => (leftRoot i, rightRoot i)) (samples F d X) := by
  rintro ⟨⟨p,s⟩,n⟩ hi ⟨⟨q,t⟩,m⟩ hj he
  have ep : p = q := congrArg (fun z => z.1.1) he
  subst q
  have es : s = t := by
    have e : (∏ r ∈ s, r) = ∏ r ∈ t, r := congrArg (fun z => z.2.1) he
    have hs := (mem_tuples.mp (mem_sample_tuple hi)).2.1
    have ht := (mem_tuples.mp (mem_sample_tuple hj)).2.1
    exact (Nat.primeFactors_prod (s := s) (fun r hr => (hs r hr).1)).symm.trans
      ((congrArg Nat.primeFactors e).trans (Nat.primeFactors_prod (fun r hr => (ht r hr).1)))
  subst t
  obtain ⟨hp,hQ,hc,_⟩ := sample_crt hd hx hi
  have hm : n = m := (root_crt_bij F _ _ hp.pos hQ hc).injOn
    (mem_sigma.mp hi).2 (mem_sigma.mp hj).2
    (Prod.ext (congrArg (fun z => z.1.2) he) (congrArg (fun z => z.2.2) he))
  rw [hm]

theorem root_product_cross (hd : 2 ≤ d) (hx : 1 < X) {x y : RootPair}
    (hx' : x ∈ (block (samples F d X) X b).image leftRoot)
    (hy' : y ∈ (block (samples F d X) X b).image rightRoot) :
    ∃ i ∈ block (samples F d X) X b, leftRoot i = x ∧ rightRoot i = y := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hx'
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hy'
  obtain ⟨hl,hbl⟩ := mem_filter.mp hl
  obtain ⟨hr,hbr⟩ := mem_filter.mp hr
  obtain ⟨hp,_,_,hlr,_⟩ := sample_crt hd hx hl
  obtain ⟨_,hQ,_,_,hrr⟩ := sample_crt hd hx hr
  have hp' := (mem_tuples.mp (mem_sample_tuple hl)).1
  have hr' := (mem_tuples.mp (mem_sample_tuple hr)).2
  have hcop : l.1.1.Coprime (rightMod r) := by
    refine Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hr'.1 q hq).1).mpr ?_
    exact (Nat.cast_lt.mp ((hr'.1 q hq).2.2.trans_le ((range_bounds hd hx).2.2.1.trans hp'.2.1))).ne'
  obtain ⟨n,hn,he⟩ := (root_crt_bij F _ _ hp.pos hQ hcop).surjOn (show
    ((leftRoot l).2, (rightRoot r).2) ∈ rootResidues F l.1.1 ×ˢ rootResidues F (rightMod r)
    from mem_product.mpr ⟨hlr,hrr⟩)
  let z : Sample := ⟨(l.1.1,r.1.2),n⟩
  have hz : z ∈ samples F d X := mem_sigma.mpr ⟨mem_tuples.mpr ⟨hp',hr'⟩,hn⟩
  have ec := congrArg Prod.fst hbl
  have ed := congrArg Prod.snd hbr
  have en := congrArg Prod.fst he
  have em := congrArg Prod.snd he
  exact ⟨z,mem_filter.mpr ⟨hz,Prod.ext ec ed⟩,Prod.ext rfl en,Prod.ext rfl em⟩

end PrimeFactors
