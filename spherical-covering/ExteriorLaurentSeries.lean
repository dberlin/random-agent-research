module

public import ExteriorLaurent
public import ExteriorSeries

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent
open Finset

variable {s w : ℕ}

def constant (a : Laurent s w) := [a]

def addSeries : List (Laurent s w) → List (Laurent s w) → List (Laurent s w)
  | [], m => m
  | l, [] => l
  | a::l, b::m => (a+b) :: addSeries l m

def negate (l : List (Laurent s w)) := l.map (-·)
def subSeries (l m : List (Laurent s w)) := addSeries l (negate m)
def scale (a : Laurent s w) (l : List (Laurent s w)) := l.map (a * ·)
def pad (n : ℕ) (l : List (Laurent s w)) := l ++ List.replicate (n-l.length) 0
def charges (l : List (Laurent s w)) (k : ℕ) : ℚ := (l[k]?.getD 0).charge

/-- Multiply by z, not by 2z-1. The two shifts of degree zero both land in degree one. -/
def mulT : List (Laurent s w) → List (Laurent s w)
  | [] => []
  | a::l => addSeries (scale (rat 1 2) (a::l))
      (addSeries (0 :: scale (rat 1 4) ((a+a)::l)) (scale (rat 1 4) l))

@[simp] lemma length_constant (a : Laurent s w) : (constant a).length = 1 := rfl

@[simp] lemma length_addSeries (l m : List (Laurent s w)) :
    (addSeries l m).length = max l.length m.length := by
  induction l generalizing m with
  | nil => simp [addSeries]
  | cons a l ih => cases m <;> simp [addSeries,ih,Nat.succ_max_succ]

@[simp] lemma length_negate (l : List (Laurent s w)) : (negate l).length = l.length := by
  simp [negate]

@[simp] lemma length_subSeries (l m : List (Laurent s w)) :
    (subSeries l m).length = max l.length m.length := by simp [subSeries]

@[simp] lemma length_scale (a : Laurent s w) (l : List (Laurent s w)) :
    (scale a l).length = l.length := by simp [scale]

@[simp] lemma length_pad (n : ℕ) (l : List (Laurent s w)) :
    (pad n l).length = max n l.length := by simp only [pad,List.length_append,List.length_replicate]; omega

@[simp] lemma length_mulT (l : List (Laurent s w)) :
    (mulT l).length = if l.isEmpty then 0 else l.length+1 := by
  cases l <;> simp [mulT]; omega

noncomputable section
variable {x y : ℂ} {a : Laurent s w} {l m : List (Laurent s w)} {f g : ℝ → ℝ}
  {r : ℝ} {c e : List ℂ}

def Realizes (x y : ℂ) (l : List (Laurent s w)) (f : ℝ → ℝ) : Prop :=
  ∃ c : List ℂ, List.Forall₂ (Eval x y) l c ∧
    f = Series.eval c.length (fun k => (c[k]?.getD 0).re)

private def value (k : ℕ) (c : List ℂ) (z : ℝ) :=
  ∑ i ∈ range c.length, (c[i]?.getD 0).re * cheb01 (k+i) z

private lemma value_zero (c : List ℂ) : value 0 c = Series.eval c.length
    (fun k => (c[k]?.getD 0).re) := by funext z; simp [value,Series.eval]

private lemma value_nil (k : ℕ) (z : ℝ) : value k [] z = 0 := by simp [value]

private lemma value_cons (k : ℕ) (u : ℂ) (c : List ℂ) (z : ℝ) :
    value k (u::c) z = u.re * cheb01 k z + value (k+1) c z := by
  rw [value,List.length_cons,sum_range_succ',add_comm]
  simp [value,Nat.add_assoc,Nat.add_comm 1]

private lemma realizes_iff : Realizes x y l f ↔
    ∃ c, List.Forall₂ (Eval x y) l c ∧ f = value 0 c := by simp only [Realizes,value_zero]

private lemma add_values (hl : List.Forall₂ (Eval x y) l c)
    (hm : List.Forall₂ (Eval x y) m e) :
    ∃ d, List.Forall₂ (Eval x y) (addSeries l m) d ∧
      ∀ k z, value k d z = value k c z + value k e z := by
  induction hl generalizing m e with
  | nil => exact ⟨e,hm,by simp [value_nil]⟩
  | @cons a u l c ha hl ih =>
    cases hm with
    | nil => exact ⟨_,.cons ha hl,by simp [value_nil]⟩
    | @cons b v m e hb hm =>
      obtain ⟨d,hd,he⟩ := ih hm
      refine ⟨_,.cons (ha.add hb) hd,fun k z => ?_⟩
      rw [value_cons,value_cons,value_cons,he,Complex.add_re]; ring

private lemma scale_values (hl : List.Forall₂ (Eval x y) l c) (ha : Eval x y a r) :
    ∃ d, List.Forall₂ (Eval x y) (scale a l) d ∧
      ∀ k z, value k d z = r * value k c z := by
  induction hl with
  | nil => exact ⟨[],.nil,by simp [value_nil]⟩
  | cons hb _ ih =>
    obtain ⟨d,hd,he⟩ := ih
    refine ⟨_,.cons (ha.mul hb) hd,fun k z => ?_⟩
    rw [value_cons,value_cons,he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]; ring

private lemma value_step (k : ℕ) (c : List ℂ) (z : ℝ) :
    value (k+2) c z + value k c z = 2*(2*z-1)*value (k+1) c z := by
  induction c generalizing k with
  | nil => simp [value_nil]
  | cons u c ih =>
    have h : cheb01 (k+2) z = 2*(2*z-1)*cheb01 (k+1) z - cheb01 k z := by
      rw [cheb01,cheb]; rfl
    rw [value_cons,value_cons,value_cons,h]
    linear_combination ih (k+1)

namespace Realizes
lemma zero (x y : ℂ) : Realizes x y ([] : List (Laurent s w)) (fun _ => 0) :=
  realizes_iff.mpr ⟨[],.nil,by funext z; rw [value_nil]⟩

lemma constant (ha : Eval x y a r) : Realizes x y (Laurent.constant a) (fun _ => r) := by
  exact realizes_iff.mpr ⟨_,.cons ha .nil,by funext z; simp [value_cons,value_nil,cheb01,cheb]⟩

lemma add (hf : Realizes x y l f) (hg : Realizes x y m g) :
    Realizes x y (addSeries l m) (fun z => f z + g z) := by
  obtain ⟨c,hc,rfl⟩ := realizes_iff.mp hf
  obtain ⟨e,he,rfl⟩ := realizes_iff.mp hg
  obtain ⟨d,hd,h⟩ := add_values hc he
  exact realizes_iff.mpr ⟨_,hd,(funext (h 0)).symm⟩

lemma neg (hf : Realizes x y l f) : Realizes x y (negate l) (fun z => -f z) := by
  obtain ⟨c,hc,rfl⟩ := realizes_iff.mp hf
  have h : ∃ d, List.Forall₂ (Eval x y) (negate l) d ∧ ∀ k z, value k d z = -value k c z := by
    clear hf
    induction hc with
    | nil => exact ⟨[],.nil,by simp [value_nil]⟩
    | cons ha _ ih =>
      obtain ⟨d,hd,he⟩ := ih
      refine ⟨_,.cons ha.neg hd,fun k z => ?_⟩
      rw [value_cons,value_cons,he,Complex.neg_re]; ring
  obtain ⟨d,hd,he⟩ := h
  exact realizes_iff.mpr ⟨_,hd,(funext (he 0)).symm⟩

lemma sub (hf : Realizes x y l f) (hg : Realizes x y m g) :
    Realizes x y (subSeries l m) (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg,subSeries] using hf.add hg.neg

lemma scale (hf : Realizes x y l f) (ha : Eval x y a r) :
    Realizes x y (Laurent.scale a l) (fun z => r*f z) := by
  obtain ⟨c,hc,rfl⟩ := realizes_iff.mp hf
  obtain ⟨d,hd,h⟩ := scale_values hc ha
  exact realizes_iff.mpr ⟨_,hd,(funext (h 0)).symm⟩

lemma mulT (hf : Realizes x y l f) : Realizes x y (Laurent.mulT l) (fun z => z*f z) := by
  obtain ⟨c,hc,rfl⟩ := realizes_iff.mp hf
  apply realizes_iff.mpr
  cases hc with
  | nil => exact ⟨[],.nil,by funext z; simp [value_nil]⟩
  | @cons a u l c ha hl =>
    have h₂ : Eval x y (rat 1 2 : Laurent s w) ((1/2:ℝ):ℂ) := by
      simpa using eval_rat x y 1 (b := 2) (by decide)
    have h₄ : Eval x y (rat 1 4 : Laurent s w) ((1/4:ℝ):ℂ) := by
      simpa using eval_rat x y 1 (b := 4) (by decide)
    obtain ⟨_,hp,ep⟩ := scale_values (.cons ha hl) h₂
    obtain ⟨_,hq,eq⟩ := scale_values (.cons (ha.add ha) hl) h₄
    obtain ⟨_,ht,et⟩ := scale_values hl h₄
    obtain ⟨_,hb,eb⟩ := add_values (.cons (eval_zero x y) hq) ht
    obtain ⟨_,hd,ed⟩ := add_values hp hb
    refine ⟨_,hd,?_⟩
    funext z
    rw [ed,ep,eb,value_cons 0 0,eq,et,value_cons,value_cons,Complex.zero_re,Complex.add_re]
    have h₀ : cheb01 0 z = 1 := rfl
    have h₁ : cheb01 1 z = 2*z-1 := rfl
    rw [h₀,h₁]
    linear_combination -1/4 * value_step 0 c z

end Realizes

private lemma pad_values (hl : List.Forall₂ (Eval x y) l c) (n : ℕ) :
    ∃ d, List.Forall₂ (Eval x y) (l ++ List.replicate n 0) d ∧
      ∀ k z, value k d z = value k c z := by
  induction hl with
  | nil =>
    induction n with
    | zero => exact ⟨[],.nil,by simp⟩
    | succ n ih =>
      obtain ⟨d,hd,he⟩ := ih
      refine ⟨_,.cons (eval_zero x y) hd,fun k z => ?_⟩
      simp only [value_cons,he,value_nil,Complex.zero_re,zero_mul,add_zero]
  | cons ha _ ih =>
    obtain ⟨d,hd,he⟩ := ih
    refine ⟨_,.cons ha hd,fun k z => ?_⟩
    rw [value_cons,value_cons,he]

lemma Realizes.pad (hf : Realizes x y l f) (n : ℕ) : Realizes x y (Laurent.pad n l) f := by
  obtain ⟨c,hc,rfl⟩ := realizes_iff.mp hf
  obtain ⟨_,hd,h⟩ := pad_values hc (n-l.length)
  exact realizes_iff.mpr ⟨_,hd,(funext (h 0)).symm⟩

private lemma eval_get (hl : List.Forall₂ (Eval x y) l c) (k : ℕ) :
    Eval x y (l[k]?.getD 0) (c[k]?.getD 0) := by
  induction hl generalizing k with
  | nil => exact eval_zero x y
  | cons ha _ ih => cases k with
    | zero => exact ha
    | succ k => exact ih k

lemma Realizes.represents_le (hf : Realizes x y l f) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {n : ℕ} (hn : l.length ≤ n) :
    Series.Represents n (fun k => (charges l k : ℝ)) f := by
  obtain ⟨c,hc,rfl⟩ := hf
  refine ⟨fun k => (c[k]?.getD 0).re,?_,fun k _ => (eval_get hc k).bound hx hy⟩
  funext z
  rw [hc.length_eq] at hn
  refine sum_subset (range_mono hn) ?_
  intro k _ hk
  simp only [mem_range,not_lt] at hk
  simp [List.getElem?_eq_none hk]

lemma Realizes.represents (hf : Realizes x y l f) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Series.Represents l.length (fun k => (charges l k : ℝ)) f := hf.represents_le hx hy le_rfl
end

/-- Downward sweep starting at degree k+1. The first two entries carry the
coefficients of the two unexpanded companion polynomials. The list contains
the completed modes from k+1 up. -/
def sweep (k : ℕ) (a : Laurent s w) : List (Laurent s w) →
    Laurent s w × Laurent s w × List (Laurent s w)
  | [] => (rat (2*(k+1:ℕ)) 1 * a, 0, [])
  | b::l =>
    let t := sweep (k+1) b l
    (rat (2*(k+1:ℕ)) 1 * a + t.2.1, t.1, (t.1+t.1)::t.2.2)

def dT : List (Laurent s w) → List (Laurent s w)
  | _::a::l =>
    let t := sweep 0 a l
    t.1::t.2.2
  | _ => []

private lemma length_sweep (k : ℕ) (a : Laurent s w) (l : List (Laurent s w)) :
    (sweep k a l).2.2.length = l.length := by
  induction l generalizing k a with
  | nil => rfl
  | cons b l ih => simp only [sweep,List.length_cons,ih]

@[simp] lemma length_dT (l : List (Laurent s w)) : (dT l).length = l.length-1 := by
  match l with
  | [] | [_] => rfl
  | _::a::l => simp [dT,length_sweep]

variable {x y u : ℂ} {a : Laurent s w} {l : List (Laurent s w)} {c : List ℂ} {f : ℝ → ℝ}

private lemma sweep_spec (k : ℕ) (ha : Eval x y a u) (hl : List.Forall₂ (Eval x y) l c) :
    ∃ A B d, Eval x y (sweep k a l).1 A ∧ Eval x y (sweep k a l).2.1 B ∧
      List.Forall₂ (Eval x y) (sweep k a l).2.2 d ∧
      ∀ z, HasDerivAt (value (k+1) (u::c))
        (A.re * companion (k+1) z + B.re * companion k z + value (k+1) d z) z := by
  have weight (j : ℕ) : Eval x y (rat (2*(j+1:ℕ)) 1 : Laurent s w) (2*((j:ℂ)+1)) := by
    simpa using eval_rat (s := s) (w := w) x y (2*(j+1:ℕ)) (b := 1) (by decide)
  induction hl generalizing k a u with
  | nil =>
    refine ⟨_,_,[],(weight k).mul ha,eval_zero x y,.nil,fun z => ?_⟩
    rw [show value (k+1) [u] = fun z => u.re * cheb01 (k+1) z by
      funext z; rw [value_cons,value_nil,add_zero]]
    apply ((mode_deriv (k+1) z).const_mul u.re).congr_deriv
    simp [value_nil,Complex.mul_re,Complex.mul_im]; ring
  | @cons b v l c hb _ ih =>
    obtain ⟨A,B,d,hA,hB,hd,he⟩ := ih (k+1) hb
    refine ⟨_,_,_,((weight k).mul ha).add hB,hA,.cons (hA.add hA) hd,fun z => ?_⟩
    rw [show value (k+1) (u::v::c) =
      fun z => u.re * cheb01 (k+1) z + value (k+2) (v::c) z by funext z; rw [value_cons]]
    apply (((mode_deriv (k+1) z).const_mul u.re).fun_add (he z)).congr_deriv
    rw [companion_step k,value_cons]
    simp [Complex.mul_re,Complex.mul_im]; ring

lemma Realizes.dT (hf : Realizes x y l f) : Realizes x y (Laurent.dT l) (deriv f) := by
  obtain ⟨c,hc,rfl⟩ := realizes_iff.mp hf
  apply realizes_iff.mpr
  cases hc with
  | nil =>
    exact ⟨[],.nil,by simp [show value 0 [] = fun _ => 0 by funext z; rw [value_nil]]⟩
  | @cons a u l c _ hl =>
    rw [show value 0 (u::c) = fun z => u.re + value 1 c z by
      funext z; rw [value_cons,show cheb01 0 z = 1 from rfl,mul_one]]
    cases hl with
    | nil =>
      refine ⟨[],.nil,?_⟩
      simp [show value 1 [] = fun _ => 0 by funext z; rw [value_nil],
        show value 0 [] = fun _ => 0 by funext z; rw [value_nil]]
    | cons hb ht =>
      obtain ⟨A,B,d,hA,_,hd,he⟩ := sweep_spec 0 hb ht
      refine ⟨_,.cons hA hd,?_⟩
      funext z
      rw [((he z).const_add u.re).deriv,value_cons]
      simp [companion,cheb01,cheb]

end SphericalCovering.AngularLoss.Exterior.C16.Laurent
