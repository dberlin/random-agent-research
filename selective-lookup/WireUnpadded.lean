module

public import WireConsequencesArity
public import WireConsequencesMask

/-! Variable fan-in at the bottom layer. Padding is used only for the internal
correlation estimate. No dummy pin occurs in the total-wire budget. -/
@[expose] public section
namespace SelectiveLookup.Wire.Unpadded
open Finset
noncomputable section
universe u

inductive Gate (O V : Type) (f : ℕ) where
  | ordinary (g : O)
  | table (n : ℕ) (hn : n ≤ f) (args : Fin n → V) (accept : Word n → Bool)

variable {b B d f n : ℕ} {O V : Type}

def Gate.pins (bill : O → ℕ) : Gate O V f → ℕ
  | .ordinary g => bill g
  | .table n _ _ _ => n

def extend (v : V) (a : Fin n → V) (i : Fin f) : V :=
  if hi : i.val < n then a ⟨i.val,hi⟩ else v

def ignore (hn : n ≤ f) (p : Word n → Bool) (x : Word f) : Bool :=
  p (fun j => x (j.castLE hn))

theorem restrict_extend (hn : n ≤ f) (v : V) (a : Fin n → V) (p : Word n → Bool)
    (read : V → Bool) : ignore hn p (fun i => read (extend v a i)) = p (fun j => read (a j)) := by
  unfold ignore
  congr 1
  funext j
  simp [extend]

structure Raw (O V : Type) (b B d f : ℕ) where
  shape : Circuit b B d
  bottom : ℕ → Gate O V f

def Raw.literal (C : Raw O V b B d f) (bill : O → ℕ) : ℕ :=
  ∑ i ∈ range (C.shape.width 0), (C.bottom i).pins bill

abbrev Plain (b B d f : ℕ) := Raw (BottomGate b B) (Var b B) b B d f
abbrev Ordinary (b B : ℕ) := Bool × List (ActiveMask.Atom b B × Bool)
abbrev Mask (b B d f : ℕ) := Raw (Ordinary b B) (ActiveMask.Atom b B) b B d f

def plainGate : Gate (BottomGate b B) (Var b B) f → Arity.Gate b B f
  | .ordinary g => .ordinary g
  | .table _ hn a p => .table (extend (.table (fun _ => false)) a) (ignore hn p)

def maskGate : Gate (Ordinary b B) (ActiveMask.Atom b B) f → ActiveMask.Gate b B f
  | .ordinary g => .ordinary g.1 g.2
  | .table _ hn a p => .table (extend (.table (fun _ => false)) a) (ignore hn p)

theorem plain_val (x : LookupInput b B) (g : Gate (BottomGate b B) (Var b B) f) :
    (plainGate g).val x = match g with
      | .ordinary h => h.val x
      | .table _ _ a p => p (fun i => (a i).val x) := by
  cases g with
  | ordinary => rfl
  | table n hn a p => exact restrict_extend hn _ a p (fun v => v.val x)

theorem mask_val (x : ActiveMask.Input b B) (g : Gate (Ordinary b B) (ActiveMask.Atom b B) f) :
    (maskGate g).val x = match g with
      | .ordinary h => ActiveMask.Gate.val x (f := f) (.ordinary h.1 h.2)
      | .table _ _ a p => p (fun i => (a i).val x) := by
  cases g with
  | ordinary => rfl
  | table n hn a p => exact restrict_extend hn _ a p (fun v => v.val x)

def padPlain (C : Plain b B d f) : Arity.Mixed b B d f := ⟨C.shape, plainGate ∘ C.bottom⟩
def padMask (C : Mask b B d f) : ActiveMask.Masked b B d f := ⟨C.shape, maskGate ∘ C.bottom⟩

/-- The transfer needs no inequality in either direction between the pin
counts before and after padding: the internal bound ignores both. -/
def pull (A : Model) (F : ℕ → ℕ → ℕ → Type 1)
    (p : ∀ {b B d}, F b B d → A.Family b B d) (bill : ∀ {b B d}, F b B d → ℕ) : Model :=
  { A with
    Family := F
    shape := fun C => A.shape (p C)
    eval := fun C => A.eval (p C)
    literalPins := bill }

theorem pull_bound (A : Model) (F : ℕ → ℕ → ℕ → Type 1)
    (p : ∀ {b B d}, F b B d → A.Family b B d) (bill : ∀ {b B d}, F b B d → ℕ)
    (five : Bool) (h : A.Bound five) : (pull A F p bill).Bound five := by
  intro ε η l r he he' hη hη' hl hr q hq
  obtain ⟨z,hz,k,hk,m,hm⟩ := h ε η l r he he' hη hη' hl hr q hq
  exact ⟨z,hz,k,hk,m,fun b hb B hl' hr' C => hm b hb B hl' hr' (p C)⟩

def plain (f : ℕ) := pull (arity f) (fun b B d => Plain b B d f) padPlain
  (fun C => C.literal fun g => g.lits.length)

def mask (f : ℕ) := pull (masked f) (fun b B d => Mask b B d f) padMask
  (fun C => C.literal fun g => g.2.length)

theorem plain_four (f : ℕ) : (plain f).Consequences.{u} false :=
  transfer _ _ (pull_bound _ _ _ _ _ (Arity.depth4 f))

theorem plain_five (f : ℕ) : (plain f).Consequences.{u} true :=
  transfer _ _ (pull_bound _ _ _ _ _ (Arity.depth5 f))

theorem mask_four (f : ℕ) : (mask f).Consequences.{u} false :=
  transfer _ _ (pull_bound _ _ _ _ _ (ActiveMask.depth4 f))

theorem mask_five (f : ℕ) : (mask f).Consequences.{u} true :=
  transfer _ _ (pull_bound _ _ _ _ _ (ActiveMask.depth5 f))

#print axioms plain_val
#print axioms mask_val
#print axioms plain_four
#print axioms plain_five
#print axioms mask_four
#print axioms mask_five
end
end SelectiveLookup.Wire.Unpadded
