import PrimeFactors.Indexed
import PrimeFactors.ModWave
import PrimeFactors.BoxProduct

/-! Constructing the rows and their weights from the short-vector parameters. -/
noncomputable section
namespace PrimeFactors
open Finset Real
open scoped Classical ComplexConjugate

structure Parameters where
  b : ℕ
  j : ℤ
  m : ℤ → ℤ
  G : ℤ → ℤ

structure Assignment where
  n : ℕ
  row : ℕ → Parameters
  idx : RootPair → ℕ
  time : RootPair → ℤ

namespace Assignment
variable (a : Assignment) (s : Finset Sample)

def fits (B C : ℝ) (d : ℕ) : Prop :=
  ∀ x ∈ s.image leftRoot,
    let r := a.row (a.idx x)
    let t := a.time x
    a.idx x < a.n ∧ t ∈ correlationInterval B ∧ 0 < r.b ∧ r.j ≠ 0 ∧
    r.m t = r.j * (x.1 : ℤ) ∧
    r.b * (x.2 : ℤ) ≡ r.G t [ZMOD (x.1 : ℤ)] ∧
    |(r.G t : ℝ)| ≤ C * B ^ (((width d : ℝ)-2)/2)

def kept : Finset Sample :=
  s.filter fun i => (modulus i.1).Coprime (a.row (a.idx (leftRoot i))).b

def active (l : ℕ) (t : ℤ) (x : RootPair) : Prop :=
  x ∈ s.image leftRoot ∧ a.idx x = l ∧ a.time x = t ∧ x.1.Coprime (a.row l).b

def coeff (h l c : ℕ) (t : ℤ) : ℂ :=
  if hT : ∃ x, a.active s l t x then
    modWave (a.row l).b ((c : ℤ) * hT.choose.1) (-((h : ℤ) * (a.row l).G t))
  else 0

def rightSet (l : ℕ) := (s.image rightRoot).filter fun i => i.1.Coprime (a.row l).b

def makeRow (h l : ℕ) : Row :=
  let r := a.row l
  { classes := range r.b
    indices := fun c => (a.rightSet s l).filter fun i => i.1 % r.b = c
    A := a.coeff s h l
    V := rowV r.b r.j r.m r.G h }

def assign (i : Sample) : Slot :=
  let x := leftRoot i
  let l := a.idx x
  (l, rightMod i % (a.row l).b, a.time x, rightRoot i)

variable {a s} {B C : ℝ} {d h : ℕ}

theorem active_unique (hf : a.fits s B C d) {l : ℕ} {t : ℤ} {x y : RootPair}
    (hx : a.active s l t x) (hy : a.active s l t y)
    (hb : ∀ z ∈ s.image leftRoot, z.2 < z.1) : x = y := by
  obtain ⟨hx',ex,tx,hc⟩ := hx
  obtain ⟨hy',ey,ty,_⟩ := hy
  obtain ⟨_,_,_,hj,hm,hg,_⟩ := hf _ hx'
  obtain ⟨_,_,_,_,hm',hg',_⟩ := hf _ hy'
  rw [ex] at hj
  rw [ex,tx] at hm hg
  rw [ey,ty] at hm' hg'
  have he : x.1 = y.1 := Int.ofNat_inj.mp (mul_left_cancel₀ hj (hm.symm.trans hm'))
  have hmod : _ ≡ ((a.row l).b : ℤ) * y.2 [ZMOD (x.1 : ℤ)] := hg.trans (by rw [he]; exact hg'.symm)
  have hm2 : (a.row l).b * x.2 ≡ (a.row l).b * y.2 [MOD x.1] :=
    Int.natCast_modEq_iff.mp (by push_cast; exact hmod)
  exact Prod.ext he ((hm2.cancel_left_of_coprime hc).eq_of_lt_of_lt (hb _ hx')
    (he.symm ▸ hb _ hy'))

theorem kept_info {i : Sample} (hi : i ∈ a.kept s) :
    i ∈ s ∧ a.active s (a.idx (leftRoot i)) (a.time (leftRoot i)) (leftRoot i) ∧
      rightRoot i ∈ a.rightSet s (a.idx (leftRoot i)) := by
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  obtain ⟨h1,h2⟩ := Nat.coprime_mul_iff_left.mp hc
  exact ⟨hi, ⟨mem_image_of_mem _ hi,rfl,rfl,h1⟩,mem_filter.mpr ⟨mem_image_of_mem _ hi,h2⟩⟩

theorem maps_slots (hf : a.fits s B C d) (h : ℕ) (i : Sample) (hi : i ∈ a.kept s) :
    a.assign i ∈ slots a.n (a.makeRow s h) B := by
  obtain ⟨_,hx,hy⟩ := kept_info hi
  obtain ⟨hl,ht,hb,_⟩ := hf _ hx.1
  exact mem_slots.mpr ⟨mem_range.mpr hl,mem_range.mpr (Nat.mod_lt _ hb),ht,
    mem_filter.mpr ⟨hy,rfl⟩⟩

variable {F : Polynomial ℤ} {X : ℝ} {b : ℕ × ℕ}

theorem left_small (hd : 2 ≤ d) (hx : 1 < X) (hs : s ⊆ samples F d X) :
    ∀ x ∈ s.image leftRoot, x.2 < x.1 := by
  intro x h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact Nat.mod_lt _ (sample_crt hd hx (hs hi)).1.pos

theorem assign_inj (hd : 2 ≤ d) (hx : 1 < X) (hs : s ⊆ samples F d X)
    (hf : a.fits s B C d) : Set.InjOn a.assign (a.kept s) := by
  intro i hi j hj he
  obtain ⟨hi,hxi,_⟩ := kept_info hi
  obtain ⟨hj,hxj,_⟩ := kept_info hj
  have hl : a.idx (leftRoot i) = a.idx (leftRoot j) := congrArg (fun z => z.1) he
  have ht : a.time (leftRoot i) = a.time (leftRoot j) := congrArg (fun z => z.2.2.1) he
  rw [hl,ht] at hxi
  exact root_product_inj hd hx (hs hi) (hs hj)
    (Prod.ext (active_unique hf hxi hxj (left_small hd hx hs)) (congrArg (fun z => z.2.2.2) he))

theorem unassigned_zero (hd : 2 ≤ d) (hx : 1 < X)
    (hs : s = block (samples F d X) X b) (a : Assignment) (h : ℕ)
    (z : Slot) (hz : z ∈ slots a.n (a.makeRow s h) B) (hn : z ∉ (a.kept s).image a.assign) :
    slotValue (a.makeRow s h) z = 0 := by
  rcases z with ⟨l,c,t,y⟩
  have hmem : y ∈ (a.rightSet s l).filter (fun i => i.1 % (a.row l).b = c) :=
    (mem_slots.mp hz).2.2.2
  obtain ⟨hy,hc⟩ := mem_filter.mp hmem
  obtain ⟨hy',hyc⟩ := mem_filter.mp hy
  have ht : ¬ ∃ x, a.active s l t x := by
    rintro ⟨x,hx',hi,hT,hcop⟩
    subst s
    obtain ⟨i,hi',el,er⟩ := root_product_cross hd hx hx' hy'
    apply hn
    apply mem_image.mpr
    have hpair : (modulus i.1).Coprime (a.row (a.idx (leftRoot i))).b := by
      change ((leftRoot i).1 * (rightRoot i).1).Coprime _
      rw [el,er,hi]
      exact Nat.coprime_mul_iff_left.mpr ⟨hcop,hyc⟩
    refine ⟨i,mem_filter.mpr ⟨hi',hpair⟩,?_⟩
    change (a.idx (leftRoot i), (rightRoot i).1 % (a.row (a.idx (leftRoot i))).b,
      a.time (leftRoot i),rightRoot i) = _
    rw [el,er,hi,hT,hc]
  change a.coeff s h l c t * _ = 0
  rw [coeff,dif_neg ht,zero_mul]

theorem coeff_active (hf : a.fits s B C d) {l : ℕ} {t : ℤ} {x : RootPair}
    (hb : ∀ z ∈ s.image leftRoot, z.2 < z.1) (ht : a.active s l t x) (c h : ℕ) :
    a.coeff s h l c t = modWave (a.row l).b ((c : ℤ) * x.1) (-((h : ℤ) * (a.row l).G t)) := by
  have he : ∃ z, a.active s l t z := ⟨_,ht⟩
  rw [coeff,dif_pos he,active_unique hf he.choose_spec ht hb]

theorem slot_phase (hd : 2 ≤ d) (hx : 1 < X) (hs : s ⊆ samples F d X)
    (hf : a.fits s B C d) (h : ℕ) {i : Sample} (hi : i ∈ a.kept s)
    (hjQ : IsCoprime (a.row (a.idx (leftRoot i))).j (rightMod i : ℤ)) :
    PhaseData d B C h i (slotValue (a.makeRow s h) (a.assign i)) := by
  obtain ⟨hi',ht,hr⟩ := kept_info hi
  obtain ⟨_,hQ,hcop,_⟩ := sample_crt hd hx (hs hi')
  let l := a.idx (leftRoot i)
  let t := a.time (leftRoot i)
  let R := a.row l
  let c := rightMod i % R.b
  obtain ⟨_,_,hb,_,hm,hg,hu⟩ := hf _ ht.1
  have hbp : IsCoprime (R.b : ℤ) (i.1.1 : ℤ) := ht.2.2.2.symm.isCoprime
  have hbQ : IsCoprime (R.b : ℤ) (rightMod i : ℤ) := (mem_filter.mp hr).2.symm.isCoprime
  have hc : (c : ℤ) ≡ (rightMod i : ℤ) [ZMOD (R.b : ℤ)] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq ..)
  have hcp : IsCoprime (c : ℤ) (R.b : ℤ) := by
    obtain ⟨w,hw⟩ := hc.dvd
    rw [show (rightMod i : ℤ) = c + (R.b : ℤ)*w by rw [← hw]; ring] at hbQ
    exact hbQ.symm.of_add_mul_left_left
  have hcm : IsCoprime (R.m t) (rightMod i : ℤ) := by
    change R.m t = R.j * (i.1.1 : ℤ) at hm
    rw [hm]
    exact hjQ.mul_left hcop.isCoprime
  have hu' := hcp.mul_left hbp.symm
  have hv' := hbQ.mul_left hcm
  obtain ⟨u,ucon⟩ := modWave_solution hu' (-((h : ℤ) * R.G t))
  obtain ⟨v,vcon⟩ := modWave_solution hv' ((h : ℤ)*R.j*(R.b * ((rightRoot i).2 : ℤ)-R.G t))
  have hup := modWave_eq hb hu' ucon
  have hvp := modWave_eq hQ hv' vcon
  rw [← mul_assoc] at ucon vcon
  have hrp : (i.2 : ℤ) ≡ ((leftRoot i).2 : ℤ) [ZMOD (i.1.1 : ℤ)] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq ..).symm
  have hrq : (i.2 : ℤ) ≡ ((rightRoot i).2 : ℤ) [ZMOD (rightMod i : ℤ)] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq ..).symm
  refine ⟨R.b,R.j,c,R.G t,(rightRoot i).2,R.m t,u,v,by exact_mod_cast hb,
    hbp,hbQ,hcop.isCoprime,hjQ,hm,hc,(hrp.mul_left _).trans hg,hrq,ucon,vcon,hu,?_⟩
  change a.coeff s h l c t * rowV R.b R.j R.m R.G h (rightRoot i) t = _
  rw [coeff_active hf (left_small hd hx hs) ht, rowV]
  simp only [Int.cast_natCast]
  exact congrArg₂ (· * ·) hup hvp

end Assignment
end PrimeFactors
