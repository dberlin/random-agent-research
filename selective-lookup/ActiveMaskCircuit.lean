module

public import ArityCircuit
public import Theorem2Statement

/-! # Independent active-position masks: circuit and restriction

Mask, table, and address variables are distinct inputs. A restriction keeps
all widths, destinations, upper rules, and occurrences (including skips).
Constants in a bottom gate are folded into its rule; unused arguments to a
bounded truth table are filled with a dummy table variable and ignored. -/

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.ActiveMask
open Finset
open scoped Classical
noncomputable section

abbrev Input (b B : ℕ) := (Fin B → Bool) × LookupInput b B

variable {b B d f : ℕ}

def target (x : Input b B) : ℝ :=
  ∏ i, if x.1 i then tableSign (x.2.1 (x.2.2 i)) else 1

inductive Atom (b B : ℕ) where
  | table (u : Word b)
  | addr (i : Fin B) (j : Fin b)
  | mask (i : Fin B)

def Atom.val (x : Input b B) : Atom b B → Bool
  | .table u => x.2.1 u
  | .addr i j => x.2.2 i j
  | .mask i => x.1 i

/-- Ordinary ANDs/ORs of literals and arbitrary truth tables of fixed arity. -/
inductive Gate (b B f : ℕ) where
  | ordinary (isAnd : Bool) (lits : List (Atom b B × Bool))
  | table (args : Fin f → Atom b B) (accept : Word f → Bool)

def Gate.val (x : Input b B) : Gate b B f → Bool
  | .ordinary a L => if a then L.all fun v => v.1.val x != v.2 else L.any fun v => v.1.val x != v.2
  | .table args h => h fun i => (args i).val x

/-- `shape` supplies exactly the charged graph and upper rules. -/
structure Masked (b B d f : ℕ) where
  shape : Circuit b B d
  bottom : ℕ → Gate b B f

namespace Masked

def vals (C : Masked b B d f) (x : Input b B) : ℕ → ℕ → ℕ → Bool
  | 0 => fun _ _ => false
  | j + 1 => fun l i =>
    if l < j then C.vals x j l i
    else if l = j then
      (if j = 0 then (C.bottom i).val x else (C.shape.upper j i).val (C.vals x j))
    else false

def eval (C : Masked b B d f) (x : Input b B) : Bool := C.vals x d (d - 1) 0

def corr (C : Masked b B d f) : ℝ :=
  |Finset.expect (univ : Finset (Input b B)) fun x => tableSign (C.eval x) * target x|

end Masked

variable (A : Fin B → Bool)

def active := univ.filter fun i => A i = true

def index : Fin (active A).card ≃ ↥(active A) := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

def fill (X : Addr b B) (z : Addr b (active A).card) : Addr b B :=
  fun i => if h : i ∈ active A then z ((index A).symm ⟨i,h⟩) else X i

lemma fill_index (X : Addr b B) (z : Addr b (active A).card) (i : Fin (active A).card) :
    fill A X z (index A i).val = z i := by simp [fill,(index A i).property]

lemma target_fill (X : Addr b B) (x : LookupInput b (active A).card) :
    target (A,x.1,fill A X x.2) = ∏ i, tableSign (x.1 (x.2 i)) := by
  unfold target
  change (∏ i, if A i then tableSign (x.1 (fill A X x.2 i)) else 1) = _
  rw [← Finset.prod_filter]
  change (∏ i ∈ active A, tableSign (x.1 (fill A X x.2 i))) = _
  rw [← Finset.prod_coe_sort (active A) (fun i => tableSign (x.1 (fill A X x.2 i))),
    ← Equiv.prod_comp (index A)]
  simp only [fill_index]

def project (X : Addr b B) : Atom b B → Bool ⊕ Var b (active A).card
  | .table u => .inr (.table u)
  | .mask i => .inl (A i)
  | .addr i j => if h : i ∈ active A then .inr (.addr ((index A).symm ⟨i,h⟩) j) else .inl (X i j)

private lemma project_val (X : Addr b B) (x : LookupInput b (active A).card) (v : Atom b B) :
    v.val (A,x.1,fill A X x.2) = (project A X v).elim id (fun z => z.val x) := by
  cases v with
  | table u => rfl
  | mask i => rfl
  | addr i j => by_cases h : i ∈ active A <;> simp [Atom.val,fill,project,h,Var.val]

/-- `none` means a deciding constant was encountered. -/
def prune (X : Addr b B) (a : Bool) : List (Atom b B × Bool) →
    Option (List (Var b (active A).card × Bool))
  | [] => some []
  | (v,n) :: L => match project A X v with
    | .inl c => if (c != n) = a then prune X a L else none
    | .inr u => (prune X a L).map ((u,n) :: ·)

def foldGate {k : ℕ} (a : Bool) : Option (List (Var b k × Bool)) → BottomGate b k
  | none => ⟨!a,[]⟩
  | some L => ⟨a,L⟩

private lemma prune_val (X : Addr b B) (a : Bool) (L : List (Atom b B × Bool))
    (x : LookupInput b (active A).card) :
    (foldGate a (prune A X a L)).val x =
      (Gate.ordinary (f := 0) a L).val (A,x.1,fill A X x.2) := by
  induction L with
  | nil => cases a <;> rfl
  | cons v L ih =>
    obtain ⟨v,n⟩ := v
    rw [prune]
    cases h : project A X v with
    | inl c =>
      have he := project_val A X x v
      rw [h] at he
      cases a <;> cases c <;> cases n <;>
        simp [Gate.val,he,foldGate,BottomGate.val] at ih ⊢ <;> exact ih
    | inr u =>
      have he := project_val A X x v
      rw [h] at he
      cases hp : prune A X a L <;> rw [hp] at ih <;> cases a <;>
        simp only [Gate.val,he,foldGate,BottomGate.val,Option.map_none,Option.map_some,
          Bool.false_eq_true,↓reduceIte,List.any_cons,List.all_cons,Sum.elim_inr] at ih ⊢ <;>
        rw [← ih] <;> simp

def dummy {k : ℕ} : Bool ⊕ Var b k → Var b k
  | .inl _ => .table (fun _ => false)
  | .inr v => v

def overrideArg {k : ℕ} (v : Bool ⊕ Var b k) (t : Bool) := v.elim id (fun _ => t)

def Gate.restrict (X : Addr b B) : Gate b B f → Arity.Gate b (active A).card f
  | .ordinary a L => .ordinary (foldGate a (prune A X a L))
  | .table u h => .table (fun i => dummy (project A X (u i)))
      (fun z => h fun i => overrideArg (project A X (u i)) (z i))

theorem Gate.restrict_val (X : Addr b B) (x : LookupInput b (active A).card) (g : Gate b B f) :
    (g.restrict A X).val x = g.val (A,x.1,fill A X x.2) := by
  cases g with
  | ordinary a L => exact prune_val A X a L x
  | table u h =>
    simp only [Gate.restrict,Arity.Gate.val,Gate.val]
    apply congrArg h; funext i
    rw [project_val]
    cases project A X (u i) <;> rfl

namespace Masked
variable (C : Masked b B d f)

/-- Pin every mask and every inactive address. The graph and its charges are
unchanged even if the active set is empty. -/
def restrict (X : Addr b B) : Arity.Mixed b (active A).card d f where
  shape := ⟨C.shape.width,fun _ => ⟨true,[]⟩,C.shape.upper⟩
  bottom i := (C.bottom i).restrict A X

theorem restrict_wf (X : Addr b B) (h : C.shape.WF) : (C.restrict A X).shape.WF :=
  ⟨h.two_le,h.output,h.wires⟩

theorem restrict_order (X : Addr b B) {q : ℕ} (h : C.shape.GroupOrderLe q) :
    (C.restrict A X).shape.GroupOrderLe q := h

theorem restrict_charges (X : Addr b B) :
    (C.restrict A X).shape.wires = C.shape.wires ∧
    (C.restrict A X).shape.outputCost = C.shape.outputCost ∧
    (C.restrict A X).shape.outputFanIn = C.shape.outputFanIn ∧
    ∀ l, (C.restrict A X).shape.outWires l = C.shape.outWires l ∧
      reach (C.restrict A X).shape l = reach C.shape l := by
  refine ⟨rfl,?_,rfl,fun _ => ⟨rfl,rfl⟩⟩
  simp only [Circuit.outputCost,restrict]
  cases (C.shape.upper (d - 1) 0).rule <;> rfl

theorem restrict_vals (X : Addr b B) (x : LookupInput b (active A).card) (n : ℕ) :
    (C.restrict A X).vals x n = C.vals (A,x.1,fill A X x.2) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext l i
    rw [Arity.Mixed.vals,Masked.vals,ih]
    simp only [restrict,Gate.restrict_val]

theorem restrict_eval (X : Addr b B) (x : LookupInput b (active A).card) :
    (C.restrict A X).eval x = C.eval (A,x.1,fill A X x.2) := by
  rw [Arity.Mixed.eval,eval,C.restrict_vals]

end Masked
end
end SelectiveLookup.ActiveMask
