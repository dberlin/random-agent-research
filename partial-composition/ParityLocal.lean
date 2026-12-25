module
public import ParityDistance
public import ParityBill

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead Signal
open scoped Classical
noncomputable section
variable {N : ℕ}

/-- Reference occurrence, with all fixed group numbers zero. -/
def point (N : ℕ) : (l : List ℕ) → Place N l
  | [] => ()
  | _ :: l => (point N l, first N)

def readsBit (N : ℕ) (l : List ℕ) (g : Mask (labels N)) : Prop :=
  ∀ (b : Bool) (a : ℕ), g.val (node N l (point N l) b 0 a) = if b then -1 else 1

def readsAll (N : ℕ) (l : List ℕ) (g : Mask (labels N)) : Prop :=
  ∀ (b : Bool) (s a : ℕ), g.val (node N l (point N l) b s a) = if b then -1 else 1

theorem readsBit_ne {l : List ℕ} {g : Mask (labels N)} (h : readsBit N l g) :
    ∃ x, g.val x ≠ 1 := ⟨node N l (point N l) true 0 0, by rw [h true 0]; norm_num⟩

theorem readsBit_nil (g : Mask (labels N)) : readsBit N [] g ↔ g.val 1 = -1 := by
  constructor
  · exact fun h => h true 0
  · intro h b a; cases b <;> simp [node,h,Mask.zero]

#check readsBit_ne
#print axioms readsBit_ne
#check readsBit_nil
#print axioms readsBit_nil
end
end PartialComposition.Secret.Linear.ParityPrice
