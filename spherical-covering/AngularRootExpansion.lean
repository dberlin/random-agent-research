module

public import AngularRootCharge
public import AngularRootSeeds

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
open Real Finset Exterior Exterior.C14 AngularBands.Polynomial
open Exterior.C16 (Gcoef Gseries deriv_Gseries)

/- Index by the final power of T, not by the Taylor order in x. In the
partial derivative the shift stays fixed: the factor T^(i-j) is external. -/
abbrev Column := ℕ → ℝ

def eval (t : ℝ) (p : Column) := ∑ i ∈ range 1161, p i * t^i

def shift (s m : ℕ) (p : Column) : Column := fun i =>
  if s ≤ i ∧ i < s+m then p (i-s) else 0

lemma eval_shift (s m : ℕ) (p : Column) (t : ℝ) (hs : s+m ≤ 1161) :
    eval t (shift s m p) = t^s * ∑ l ∈ range m, p l*t^l := by
  unfold eval
  rw [← sum_subset (range_mono hs) (fun i _ hi => by
    simp [shift,show ¬i < s+m by simpa using hi]),sum_range_add]
  rw [sum_eq_zero (s := range s) (fun i hi => by simp [shift,not_le.mpr (mem_range.mp hi)]),
    zero_add,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [shift,ite_eq_left ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (mem_range.mp hi) _⟩,
    Nat.add_sub_cancel_left,pow_add]
  ring

lemma eval_sum (s : Finset ℕ) (p : ℕ → Column) (t : ℝ) :
    eval t (fun i => ∑ j ∈ s, p j i) = ∑ j ∈ s, eval t (p j) := by
  simp only [eval,sum_mul]
  exact sum_comm

lemma eval_scale (a t : ℝ) (p : Column) : eval t (fun i => a*p i) = a*eval t p := by
  simp only [eval,mul_sum,mul_assoc]

lemma eval_sub (p q : Column) (t : ℝ) :
    eval t (fun i => p i-q i) = eval t p-eval t q := by
  simp only [eval,sub_mul,sum_sub_distrib]

def speed (n : ℕ) (K : ℝ) := axis n K 1

def column (n : ℕ) (K : ℝ) (p : Column) (s : ℕ) (dx : Bool) : Column :=
  if dx then shift s 1121 (fun l => ((l:ℝ)+1)*p (l+1)*speed n K^l)
  else shift s 1122 (fun l => p l*speed n K^l)

variable {n m j k s z : ℕ} {K : ℝ}

lemma plain (p : Column) (hs : s ≤ 39) (t : ℝ) :
    eval t (column n K p s false) = t^s * ∑ l ∈ range 1122, p l*axis n K t^l := by
  rw [column,ite_eq_right (by decide),eval_shift _ _ _ _ (by omega)]
  simp only [speed,axis,mul_one,mul_pow,mul_assoc]

lemma partialX (p : Column) (hs : s ≤ 39) (t : ℝ) :
    eval t (column n K p s true) =
      t^s * ∑ l ∈ range 1121, ((l:ℝ)+1)*p (l+1)*axis n K t^l := by
  rw [column,ite_eq_left rfl,eval_shift _ _ _ _ (by omega)]
  simp only [speed,axis,mul_one,mul_pow,mul_assoc]

lemma series_column (hs : s ≤ 39) (dx : Bool) (t : ℝ) :
    eval t (column n K (coef n m j) s dx) = t^s *
      (if dx then deriv (series n m j 1122) (axis n K t) else series n m j 1122 (axis n K t)) := by
  cases dx
  · exact plain _ hs t
  rw [partialX _ hs,ite_eq_left rfl,(series_deriv n m j 1121 _).deriv,series]
  apply congrArg (fun y : ℝ => t^s*y)
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [coef]
  field_simp

def guide (n : ℕ) (K : ℝ) (dx : Bool) :=
  column n K (fun i => (Gcoef (invDim n) i : ℝ)) 0 dx

lemma eval_guide (dx : Bool) (t : ℝ) :
    eval t (guide n K dx) =
      if dx then deriv (Gseries n 1122) (axis n K t) else Gseries n 1122 (axis n K t) := by
  cases dx
  · rw [guide,plain _ (by decide),pow_zero,one_mul]; rfl
  rw [guide,partialX _ (by decide),pow_zero,one_mul,ite_eq_left rfl,deriv_Gseries n 1121]

def expand (n : ℕ) (K : ℝ) (k : ℕ) (h : Column) (a b z : ℕ) (dx : Bool) : Column := fun l =>
  ∑ i ∈ range (k+1), h i * ∑ j ∈ range (i+1), ((i.choose j:ℝ)*(√K/n)^j) *
    column n K (coef n (i+a+b) (j+b)) (z+(i-j)) dx l

lemma eval_expand (hk : k+z ≤ 39) (a b : ℕ) (dx : Bool) (h : Column) (t : ℝ) :
    eval t (expand n K k h a b z dx) = t^z *
      (if dx then expandPolyX n K t (axis n K t) k h a b
       else expandPoly n K t (axis n K t) k h a b) := by
  unfold expand
  rw [eval_sum]
  cases dx <;> simp only [Bool.false_eq_true,↓reduceIte,expandPoly,expandPolyX,mixedPoly,mixedPolyX]
  all_goals
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [eval_scale,eval_sum]
    simp only [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hs : z+(i-j) ≤ 39 := by have := mem_range.mp hi; omega
    rw [eval_scale,series_column hs,pow_add]
    simp only [Bool.false_eq_true,↓reduceIte]
    ring

def first (n : ℕ) (K L : ℝ) (k : ℕ) (H : Column) : Column := fun l =>
  L*guide n K false l - (expand n K k H 1 0 1 false l -
    (1-1/(n:ℝ))*√K*expand n K k H 0 1 0 false l) - column n K (coef n 0 0) 0 false l

def second (n : ℕ) (K L : ℝ) (k : ℕ) (H C : Column) : Column := fun l =>
  L*guide n K true l - (expand n K k H 1 0 1 true l -
    (1-1/(n:ℝ))*√K*expand n K k H 0 1 0 true l) - √K*expand n K k C 1 0 0 false l -
    column n K (coef n 0 0) 0 true l

def third (n : ℕ) (K : ℝ) (k : ℕ) (C B : Column) : Column := fun l =>
  √K*expand n K k C 0 1 0 false l - expand n K k B 0 0 0 false l

theorem eval_first (hk : k ≤ 38) (L : ℝ) (H : Column) (t : ℝ) :
    eval t (first n K L k H) = N1 n K L k H t := by
  unfold first
  rw [eval_sub,eval_sub,eval_scale,eval_guide,eval_sub,eval_scale,
    eval_expand (by omega),eval_expand (by omega),series_column (by decide)]
  simp only [N1,Bool.false_eq_true,↓reduceIte,pow_zero,pow_one,one_mul]

theorem eval_second (hk : k ≤ 38) (L : ℝ) (H C : Column) (t : ℝ) :
    eval t (second n K L k H C) = N2 n K L k H C t := by
  unfold second
  rw [eval_sub,eval_sub,eval_sub,eval_scale,eval_guide,eval_sub,eval_scale,
    eval_expand (by omega),eval_expand (by omega),eval_scale,eval_expand (by omega),
    series_column (by decide)]
  simp only [N2,Bool.false_eq_true,↓reduceIte,pow_zero,pow_one,one_mul]

theorem eval_third (hk : k ≤ 38) (C B : Column) (t : ℝ) :
    eval t (third n K k C B) = N3 n K k C B t := by
  unfold third
  rw [eval_sub,eval_scale,eval_expand (by omega),eval_expand (by omega)]
  simp only [N3,Bool.false_eq_true,↓reduceIte,pow_zero,one_mul]

open Exterior.C16.Arithmetic (power)

private lemma power_eq (p : List ℤ) (t : ℝ) (m : ℕ) (hp : p.length ≤ m) :
    ∑ i ∈ range m, ((p[i]?.getD 0:ℤ):ℝ)*t^i = power t p := by
  induction m generalizing p with
  | zero =>
    have : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hp)
    simp [this,power]
  | succ m ih =>
    cases p with
    | nil => simp [power]
    | cons a p =>
      rw [sum_range_succ']
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,pow_zero,
        mul_one,pow_succ,← mul_assoc]
      rw [← sum_mul,ih p (by simpa using hp),power]
      ring

def tick (p : List ℤ) (i : ℕ) : ℝ := (p[i]?.getD 0:ℤ) / (Ticks.den:ℝ)

lemma eval_tick (p : List ℤ) (hp : p.length ≤ 1161) (t : ℝ) :
    eval t (tick p) = Ticks.center p t := by
  simp only [eval,tick,div_mul_eq_mul_div,← sum_div,power_eq p t 1161 hp,Ticks.center]

def Close (f : Column) (p : List ℤ) :=
  ∑ l ∈ range 1161, |f l - tick p l| ≤ 1/10^18

theorem Close.matches {f : Column} {g : ℝ → ℝ} {p : List ℤ}
    (h : Close f p) (hp : p.length ≤ 1161) (he : ∀ t, eval t f = g t) : Ticks.Matches g p := by
  refine ⟨fun i => f i-tick p i,h,fun t => ?_⟩
  change g t = Ticks.center p t + eval t (fun i => f i-tick p i)
  rw [eval_sub,he,eval_tick p hp,add_sub_cancel]

theorem inputs
    (h₁ : Close (first 46 6.5 proposal.L 30 proposal.H) Ticks.price)
    (h₂ : Close (second 46 6.5 proposal.L 30 proposal.H proposal.C) Ticks.partialX)
    (h₃ : Close (third 46 6.5 30 proposal.C proposal.B) Ticks.balance)
    (hc : proposal.Cones .initial 46 6.5 0.75) : AngularInputs 46 6.5 .initial :=
  Ticks.inputs_of_rows (h₁.matches (by decide +kernel) (eval_first (by decide) _ _))
    (h₂.matches (by decide +kernel) (eval_second (by decide) _ _ _))
    (h₃.matches (by decide +kernel) (eval_third (by decide) _ _)) hc

end SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
end
