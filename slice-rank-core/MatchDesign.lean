module

public import MonomialCoverGuard

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover
open Classical Finset Guard

/-- Effective inputs, point rows (including marks and any padding), and
one partial matching indexed by private tuples per gadget. No fields yet. -/
structure Design (r t : ℕ) (U G D : Type) where
  plain : G → Fin r → U
  marked : Finset G
  edge : D → Tuple r t → Option (Fin r → U)

namespace Design
variable {r t : ℕ} {U G D : Type} (P : Design r t U G D)

def Hit (C : Finset (Fin r × U)) (x : Fin r → U) := ∃ i, (i,x i) ∈ C

def Miss (C : Finset (Fin r × U)) (d : D) (e : Tuple r t) :=
  ∃ x, P.edge d e = some x ∧ ¬ Hit C x

def Meets (C : Finset (Fin r × U)) :=
  ∀ d e f, P.Miss C d e → P.Miss C d f → e = f

/-- The base price already includes the last, marked point. -/
structure Priced (b : ℕ) : Prop where
  lower : ∀ C, P.Meets C → (∀ z, Hit C (P.plain z)) → b ≤ C.card
  expose : ∀ z ∈ P.marked, ∃ C, C.card + 1 ≤ b ∧ P.Meets C ∧
    ∀ w, w ≠ z → Hit C (P.plain w)

abbrev Private (r t : ℕ) := Atom r t 0 ⊕ Example.Link r t 0
abbrev Input (r t : ℕ) (U D : Type) := U ⊕ D × Private r t
abbrev Label (r t : ℕ) (G D : Type) := G ⊕ D × (Example.Link r t 0 ⊕ Tuple r t)

/-- The rows of the realization use at most two disjoint input points. -/
def left (hr : 3 ≤ r) : Label r t G D → Fin r → Input r t U D
  | .inl z, i => .inl (P.plain z i)
  | .inr (d,.inl z), i => .inr (d,Example.vertex hr (.inr (.inl z)) i)
  | .inr (d,.inr e), i => .inr (d,.inl (.x i (e i)))

def right : Label r t G D → Option (Fin r → Input r t U D)
  | .inl _ | .inr (_,.inl _) => none
  | .inr (d,.inr e) => (P.edge d e).map (fun x i => .inl (x i))

variable [Fintype D]

def fee (r t : ℕ) (D : Type) [Fintype D] := Fintype.card D * (r * (2*t-1) + 1)

def Pays (hr : 3 ≤ r) (C : Finset (Fin r × Input r t U D))
    (B : Finset (Label r t G D)) := ∀ z, z ∉ B →
      Hit C (P.left hr z) ∧ ∀ x, P.right z = some x → Hit C x

#check Priced
#check Pays
end Design
end SliceCore.Block.Rectangular.MonomialCover
