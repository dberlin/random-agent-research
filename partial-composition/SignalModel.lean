module
public import PadTree

@[expose] public section
namespace PartialComposition.Secret.Linear.Signal
open LocalRead
variable {N : ℕ}

/-- The slot is shared by siblings; the low field is local to one child. -/
def node (N : ℕ) : (l : List ℕ) → Place N l → Bool → ℕ → ℕ → ℕ
  | [], _, b, _, _ => b.toNat
  | t :: l, p, b, s, a => finish t l p.2 s a b

def Next (v : Valid N) (l : List ℕ) (p : Place N l) (b : Bool) (g : Group N → Bool) : Prop :=
  ∃ a r : ℕ, ∀ j, g j = halfBit v j (node N l p b 0 a) r

/-- Fix every slot to zero. The low fields and pattern ranks remain free. -/
def Live (v : Valid N) : (l : List ℕ) → Bool → (Place N l → Bool) → Prop
  | [], b, f => ∀ p, f p = b
  | _ :: l, b, f => ∃ g, Live v l b g ∧ ∀ p, Next v l p (g p) (fun j => f (p,j))

def Stops (v : Valid N) (l : List ℕ) (p : Place N l) (J : Finset (Group N)) : Prop :=
  ∀ b c g h, Next v l p b g → Next v l p c h → (∀ j ∈ J, g j = h j) → b = c

def Reads (v : Valid N) (l : List ℕ) (S : Finset (Place N l)) : Prop :=
  ∀ b c g h, Live v l b g → Live v l c h → (∀ p ∈ S, g p = h p) → b = c

end PartialComposition.Secret.Linear.Signal
