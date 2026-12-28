import PrimeFactors.Differencing

/-!
# Repeated differencing in Lemma 3.4

At each step the first periodic factor is removed. The other factors
and the distinguished function W are replaced by their differences.
The bound on terminal sums is needed only on integer subintervals of
the original interval and only at the prescribed shifts.
-/

noncomputable section
namespace PrimeFactors
open Finset
open scoped ComplexConjugate

/-- Multiplicative difference with shift v. -/
def mulDiff (v : ℤ) (f : ℤ → ℂ) (t : ℤ) : ℂ := f (t + v) * conj (f t)

/-- Apply the shifts in list order. -/
def iterDiff (vs : List ℤ) (f : ℤ → ℂ) : ℤ → ℂ :=
  vs.foldl (fun g v => mulDiff v g) f

/-- Each period q contributes one shift aq with 1 ≤ a ≤ H. -/
def ValidShifts (H : ℕ) (qs : List ℕ) (vs : List ℤ) : Prop :=
  List.Forall₂ (fun (q : ℕ) (v : ℤ) => ∃ a : ℕ, 1 ≤ a ∧ a ≤ H ∧ v = (a : ℤ) * q) qs vs

/-- Each entry records a period and its associated function. -/
abbrev PeriodFactor := ℕ × (ℤ → ℂ)

def ValidFactors (B : ℝ) (H : ℕ) (P : List PeriodFactor) : Prop :=
  ∀ e ∈ P, (H : ℝ) * e.1 ≤ B ∧ (∀ t, ‖e.2 t‖ ≤ 1) ∧ Function.Periodic e.2 (e.1 : ℤ)

/-- W times the product of the periodic factors. -/
def withFactors (P : List PeriodFactor) (W : ℤ → ℂ) (t : ℤ) : ℂ :=
  W t * (P.map (fun e => e.2 t)).prod

theorem mulDiff_bounded {f : ℤ → ℂ} (hf : ∀ t, ‖f t‖ ≤ 1) (v : ℤ) :
    ∀ t, ‖mulDiff v f t‖ ≤ 1 := by
  intro t
  rw [mulDiff, norm_mul, Complex.norm_conj]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)

theorem mulDiff_periodic {f : ℤ → ℂ} {q : ℤ} (hf : Function.Periodic f q) (v : ℤ) :
    Function.Periodic (mulDiff v f) q := by
  intro t
  unfold mulDiff
  rw [add_right_comm t q v, hf (t + v), hf t]

theorem mulDiff_mul (f g : ℤ → ℂ) (v t : ℤ) :
    mulDiff v (fun x => f x * g x) t = mulDiff v f t * mulDiff v g t := by
  simp only [mulDiff, map_mul]
  ring

/-- The order of applying two multiplicative differences is immaterial. -/
theorem mulDiff_comm (f : ℤ → ℂ) (v u : ℤ) :
    mulDiff v (mulDiff u f) = mulDiff u (mulDiff v f) := by
  funext t
  simp only [mulDiff, map_mul, add_right_comm t v u]
  ring

theorem overlap_eq_interval {L R v : ℤ} (hv : 0 ≤ v) (V : ℤ → ℂ) :
    overlap (Icc L R) V v = ∑ t ∈ Icc L (R - v), mulDiff v V t := by
  have h : (Icc L R).filter (fun t => t + v ∈ Icc L R) = Icc L (R - v) := by
    ext t
    simp only [mem_filter, mem_Icc]
    omega
  rw [overlap, h]
  rfl

lemma withFactors_cons (e : PeriodFactor) (P : List PeriodFactor) (W : ℤ → ℂ) :
    withFactors (e :: P) W = fun t => e.2 t * withFactors P W t := by
  funext t
  simp only [withFactors, List.map_cons, List.prod_cons]
  ring

lemma withFactors_bounded {B : ℝ} {H : ℕ} {P : List PeriodFactor} {W : ℤ → ℂ}
    (hp : ValidFactors B H P) (hw : ∀ t, ‖W t‖ ≤ 1) : ∀ t, ‖withFactors P W t‖ ≤ 1 := by
  induction P with
  | nil => simpa [withFactors] using hw
  | cons e P ih =>
    have h := ih (fun f hf => hp f (List.mem_cons_of_mem _ hf))
    intro t
    rw [withFactors_cons, norm_mul]
    exact mul_le_one₀ ((hp e (by simp)).2.1 t) (norm_nonneg _) (h t)

def diffFactors (v : ℤ) (P : List PeriodFactor) : List PeriodFactor :=
  P.map (fun e => (e.1, mulDiff v e.2))

lemma diffFactors_valid {B : ℝ} {H : ℕ} {P : List PeriodFactor}
    (hp : ValidFactors B H P) (v : ℤ) : ValidFactors B H (diffFactors v P) := by
  intro e he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
  obtain ⟨hs, hb, hq⟩ := hp f hf
  exact ⟨hs, mulDiff_bounded hb v, mulDiff_periodic hq v⟩

lemma diff_withFactors (v : ℤ) (P : List PeriodFactor) (W : ℤ → ℂ) :
    mulDiff v (withFactors P W) = withFactors (diffFactors v P) (mulDiff v W) := by
  induction P with
  | nil =>
    have h (f : ℤ → ℂ) : withFactors [] f = f := by funext t; simp [withFactors]
    rw [h]
    exact (h _).symm
  | cons e P ih =>
    change mulDiff v (withFactors (e :: P) W) =
      withFactors ((e.1, mulDiff v e.2) :: diffFactors v P) (mulDiff v W)
    rw [withFactors_cons, withFactors_cons]
    funext t
    rw [mulDiff_mul, ih]

/-- The constant after k steps is independent of the periods and of B. -/
def diffConstant (k : ℕ) : ℝ := 60 ^ (2 ^ k - 1 : ℕ)

theorem diffConstant_ge_one (k : ℕ) : 1 ≤ diffConstant k :=
  one_le_pow₀ (by norm_num)

private lemma diffConstant_succ (k : ℕ) :
    diffConstant (k + 1) = 60 ^ (2 ^ k : ℕ) * diffConstant k := by
  have hp : 0 < (2 : ℕ) ^ k := by positivity
  have he : (2 ^ (k + 1) - 1 : ℕ) = 2 ^ k + (2 ^ k - 1) := by
    rw [pow_succ]
    omega
  rw [diffConstant, diffConstant, he, pow_add]

/-- The repeated squaring keeps a single term 1/H. -/
lemma raise_step {k : ℕ} {x y h T : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hT : 0 ≤ T) (hstep : x ^ 2 ≤ 30 * (h + y))
    (hprev : y ^ (2 ^ k : ℕ) ≤ diffConstant k * (h + T)) :
    x ^ (2 ^ (k + 1) : ℕ) ≤ diffConstant (k + 1) * (h + T) := by
  have hm : max h y ^ (2 ^ k : ℕ) ≤ diffConstant k * (h + T) := by
    rcases le_total h y with hl | hl
    · rwa [max_eq_right hl]
    · rw [max_eq_left hl]
      refine (pow_le_of_le_one hh hh1 (by positivity)).trans ?_
      exact (le_add_of_nonneg_right hT).trans
        (le_mul_of_one_le_left (add_nonneg hh hT) (diffConstant_ge_one _))
  have hsq : x ^ 2 ≤ 60 * max h y := by linarith [le_max_left h y, le_max_right h y]
  rw [pow_succ' (2 : ℕ) k, pow_mul, diffConstant_succ, mul_assoc]
  refine (pow_le_pow_left₀ (sq_nonneg _) hsq _).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- The full iterated inequality with exponent 2^k for k periodic factors.
The terminal hypothesis concerns only differences of W, with all the other
periodic factors gone. -/
theorem iterated_differencing {L R : ℤ} {B T : ℝ} {H : ℕ}
    (P : List PeriodFactor) (W : ℤ → ℂ)
    (hB : 0 < B) (hH : 1 ≤ H) (hJ : ((Icc L R).card : ℝ) ≤ 5 * B) (hT : 0 ≤ T)
    (hp : ValidFactors B H P) (hw : ∀ t, ‖W t‖ ≤ 1)
    (hterminal : ∀ vs, ValidShifts H (P.map Prod.fst) vs →
      ∀ l r : ℤ, Icc l r ⊆ Icc L R →
        ‖∑ t ∈ Icc l r, iterDiff vs W t‖ / B ≤ T) :
    (‖∑ t ∈ Icc L R, withFactors P W t‖ / B) ^ (2 ^ P.length : ℕ) ≤
      diffConstant P.length * (1 / (H : ℝ) + T) := by
  generalize hk : P.length = k
  induction k generalizing L R P W with
  | zero =>
    have he : P = [] := List.length_eq_zero_iff.mp hk
    subst P
    have h := hterminal [] List.Forall₂.nil L R (Subset.refl _)
    simp only [iterDiff, List.foldl_nil] at h
    simpa [withFactors, diffConstant] using h.trans (le_add_of_nonneg_left
      (show 0 ≤ 1 / (H : ℝ) by positivity))
  | succ k ih =>
    cases P with
    | nil => simp at hk
    | cons e P =>
      have hk' : P.length = k := Nat.succ.inj hk
      have hp' : ValidFactors B H P := fun f hf => hp f (List.mem_cons_of_mem _ hf)
      obtain ⟨hs, hu, hper⟩ := hp e (by simp)
      let F := withFactors P W
      let corr := fun a : ℕ => ‖overlap (Icc L R) F ((a : ℤ) * e.1)‖ / B
      obtain ⟨a, ha, hmax⟩ := exists_max_image (Icc 1 H) corr (nonempty_Icc.mpr hH)
      let v := (a : ℤ) * e.1
      have hv : 0 ≤ v := by unfold v; positivity
      have hsub : Icc L (R - v) ⊆ Icc L R := Icc_subset_Icc_right (by omega)
      have hsize := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)).trans hJ
      have hstep := differencing hB hH hJ hs
        (show 0 ≤ corr a from div_nonneg (norm_nonneg _) hB.le)
        hu (withFactors_bounded hp' hw) hper (fun b blo bhi => hmax b (mem_Icc.mpr ⟨blo, bhi⟩))
      have hH' : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
      rw [withFactors_cons]
      refine raise_step (k := k) (one_div_pos.mpr hH').le
        ((div_le_one hH').mpr (by exact_mod_cast hH)) hT hstep ?_
      change (‖overlap (Icc L R) (withFactors P W) v‖ / B) ^ (2 ^ k : ℕ) ≤ _
      rw [overlap_eq_interval hv, diff_withFactors]
      refine ih (diffFactors v P) (mulDiff v W) hsize (diffFactors_valid hp' v)
        (mulDiff_bounded hw v) ?_ (by simp [diffFactors, hk'])
      intro vs hvs l r hll
      have hvs' : ValidShifts H (P.map Prod.fst) vs := by
        simpa [diffFactors, Function.comp_def] using hvs
      obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp ha
      exact hterminal (v :: vs) (List.Forall₂.cons ⟨a, ha₁, ha₂, rfl⟩ hvs') l r
        (hll.trans hsub)

end PrimeFactors
end
