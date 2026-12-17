module
public import PartialComposition
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace PartialComposition
open Finset
open scoped Classical
noncomputable section

/-- Polynomials restricted to a set of points, generated from the coordinate
functions. The indices on products add, so this is total degree. -/
inductive Deg {I Ω : Type} (x : I → Ω → ℝ) : ℕ → (Ω → ℝ) → Prop where
  | const (a : ℝ) : Deg x 0 (fun _ => a)
  | var (i : I) : Deg x 1 (x i)
  | add {d p q} : Deg x d p → Deg x d q → Deg x d (fun z => p z+q z)
  | mul {a b p q} : Deg x a p → Deg x b q → Deg x (a+b) (fun z => p z*q z)
  | mono {a b p} : Deg x a p → a≤b → Deg x b p

variable {I Ω J : Type} {x : I → Ω → ℝ} {a b d : ℕ} {p q : Ω → ℝ}
namespace Deg

theorem constant (a : ℝ) : Deg x d (fun _ => a) := (Deg.const a).mono (Nat.zero_le _)

theorem smul (c : ℝ) (h : Deg x d p) : Deg x d (fun z => c*p z) := by
  simpa only [zero_add] using (Deg.const c).mul h

theorem neg (h : Deg x d p) : Deg x d (fun z => -p z) := by simpa using h.smul (-1)

theorem div (h : Deg x d p) (a : ℝ) : Deg x d (fun z => p z/a) := by
  simpa only [div_eq_inv_mul] using h.smul a⁻¹

theorem sub (h : Deg x d p) (g : Deg x d q) : Deg x d (fun z => p z-q z) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem pow (h : Deg x d p) (k : ℕ) : Deg x (k*d) (fun z => (p z)^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact constant _
  | succ k ih => simpa only [pow_succ,Nat.succ_mul] using ih.mul h

theorem sum (s : Finset J) (f : J → Ω → ℝ) (h : ∀ j ∈ s,Deg x d (f j)) :
    Deg x d (fun z => ∑ j ∈ s,f j z) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact constant _
  | @insert j s g ih =>
    simp only [sum_insert g]; exact (h _ (mem_insert_self ..)).add (ih fun i hi => h _ (mem_insert_of_mem hi))

theorem prod (s : Finset J) (f : J → Ω → ℝ) (h : ∀ j ∈ s,Deg x 1 (f j)) :
    Deg x s.card (fun z => ∏ j ∈ s,f j z) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact constant _
  | @insert j s g ih =>
    simp only [prod_insert g,card_insert_of_notMem g,add_comm s.card 1]
    exact (h _ (mem_insert_self ..)).mul (ih fun i hi => h _ (mem_insert_of_mem hi))

theorem subst {K Y : Type} {y : K → Y → ℝ} (h : Deg x d p) (u : Y → Ω)
    (l : ∀ i, Deg y a (fun z => x i (u z))) : Deg y (d*a) (fun z => p (u z)) := by
  induction h with
  | const => exact constant _
  | var i => simpa using l i
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => rw [Nat.add_mul]; exact ih.mul jh
  | mono _ t ih => exact ih.mono (Nat.mul_le_mul_right _ t)
end Deg

def sgn (w : Bool) : ℝ := if w then 1 else -1
abbrev Cube (I : Type) := I → Bool
abbrev Promise (Ω : Type) := Ω → Option Bool

def bit (i : I) (z : Cube I) := sgn (z i)

theorem sgn_sq (w : Bool) : (sgn w)^2 = 1 := by cases w <;> norm_num [sgn]

theorem abs_sgn (w : Bool) : |sgn w| = 1 := by cases w <;> norm_num [sgn]

/-- A representation includes only an encoding by bits, not assumptions
on promises or on the values of approximants. -/
structure Bits (I Ω : Type) where
  encode : Ω → Cube I
  inj : Function.Injective encode

def ordinary (I : Type) : Bits I (Cube I) := ⟨id,Function.injective_id⟩

def Bits.coord (B : Bits I Ω) (i : I) (z : Ω) := bit i (B.encode z)

def Approx (B : Bits I Ω) (f : Promise Ω) (d : ℕ) (p : Ω → ℝ) (a : ℝ) :=
  Deg B.coord d p ∧ (∀ z,|p z| ≤ 1) ∧ ∀ z w,f z = some w → a ≤ sgn w*p z

variable [Fintype I] [Fintype Ω]

theorem exactDegree (B : Bits I Ω) (p : Ω → ℝ) : Deg B.coord (Fintype.card I) p := by
  let δ := fun (z : Ω) i y => (1+B.coord i z*B.coord i y)/2
  have e (z y : Ω) : (∏ i,δ z i y) = if z=y then 1 else 0 := by
    by_cases h : z=y
    · subst z; rw [ite_eq_left rfl]; apply prod_eq_one; intro i _
      simp [δ,Bits.coord,bit,← sq,sgn_sq]
    · rw [ite_eq_right h]
      obtain ⟨i,g⟩ := Function.ne_iff.mp (B.inj.ne h)
      apply prod_eq_zero (mem_univ i)
      unfold δ Bits.coord bit; cases l : B.encode z i <;> cases r : B.encode y i <;>
        simp [l,r] at g <;> norm_num [sgn]
  have t := Deg.sum (x:=B.coord) (d:=Fintype.card I) univ (fun z y => p z*∏ i,δ z i y) (by
    intro z _; apply Deg.smul
    rw [← card_univ]; exact Deg.prod univ (δ z) (fun i _ =>
      ((Deg.constant 1).add ((Deg.var i).smul (B.coord i z))).div 2))
  simpa only [e,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using t

theorem exists_degree (B : Bits I Ω) (f : Promise Ω) : ∃ d,∃ p,Approx B f d p (1/3) := by
  let p := fun z => (f z).elim 0 sgn
  refine ⟨_,p,exactDegree B p,?_,?_⟩
  · intro z; unfold p; cases f z <;> simp [abs_sgn]
  · intro z w e; simp only [p,e,Option.elim_some,← sq,sgn_sq]; norm_num

def degree (B : Bits I Ω) (f : Promise Ω) := Nat.find (exists_degree B f)

theorem optimal (B : Bits I Ω) (f : Promise Ω) : ∃ p, Approx B f (degree B f) p (1/3) :=
  Nat.find_spec (exists_degree B f)

theorem minimum {B : Bits I Ω} {f : Promise Ω} (h : Approx B f d p (1/3)) : degree B f ≤ d :=
  Nat.find_min' (exists_degree B f) ⟨p,h⟩

abbrev bdeg (f : Promise (Cube I)) := degree (ordinary I) f

abbrev Blocks {I : Type} (J : I → Type) := (i : I) → Cube (J i)

def blocks (J : I → Type) : Bits (Sigma J) (Blocks J) :=
  ⟨fun x i => x i.1 i.2,fun _ _ h => by funext i j; exact congrFun h ⟨i,j⟩⟩

def agrees {J : I → Type} (g : ∀ i,Promise (Cube (J i))) (x : Blocks J) (z : Cube I) :=
  ∀ i w,g i (x i) = some w → z i=w

def complete {J : I → Type} (g : ∀ i,Promise (Cube (J i))) (x : Blocks J) (z : Cube I) :=
  ∀ i,g i (x i) = some (z i)

def composition {J : I → Type} (f : Promise (Cube I)) (g : ∀ i,Promise (Cube (J i))) : Promise (Blocks J) :=
  fun x => if h : ∃ z,complete g x z then f h.choose else none

def wildcard {J : I → Type} (f : Promise (Cube I)) (g : ∀ i,Promise (Cube (J i))) : Promise (Blocks J) :=
  fun x => if h : ∃ w,∀ z,agrees g x z → f z=some w then some h.choose else none

def Extends (f g : Promise Ω) := ∀ z w,f z=some w → g z=some w

theorem composition_le_wildcard {J : I → Type} (f : Promise (Cube I)) (g : ∀ i,Promise (Cube (J i))) :
    Extends (composition f g) (wildcard f g) := by
  intro x w; rw [composition,wildcard]; split
  · rename_i h; intro q
    have p : ∃ w,∀ z,agrees g x z → f z=some w := by
      refine ⟨w,fun z t => ?_⟩
      have r : z=h.choose := funext fun i => t i _ (h.choose_spec i)
      rw [r,q]
    rw [dite_eq_left p,← q, p.choose_spec h.choose]
    intro i v e; exact Option.some.inj ((h.choose_spec i).symm.trans e)
  · simp

theorem degree_mono {f g : Promise Ω} (B : Bits I Ω) (h : Extends f g) : degree B f ≤ degree B g := by
  obtain ⟨p,t,u,v⟩ := optimal B g; exact minimum (p:=p) ⟨t,u,fun z w q => v z w (h z w q)⟩

#print axioms exactDegree
#print axioms degree_mono
#print axioms composition_le_wildcard
end
end PartialComposition
