module

public import AxisSystem

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical

/-- A genuine set partition. Block names are the blocks themselves. -/
structure Pattern (I : Type) where
  parts : Finset (Finset I)
  nonempty : ∀ B ∈ parts, B.Nonempty
  unique : ∀ i, ∃! B, B ∈ parts ∧ i ∈ B

variable {I V J F : Type} [Field F] {l : ℕ}

def Realizes (T : Table I V F) (p : Fin l → Pattern I) : Prop :=
  ∃ f : Fin l → Finset I → Table I V F,
    (∀ j B, B ∈ (p j).parts → On B (f j B)) ∧
    ∀ x, T x = ∑ j, ∏ B ∈ (p j).parts, f j B x

/-- Row completion against every system of at most t generators. -/
def Complete [Fintype I] (T : Table I V F) (s : I) (u : V) (t : ℕ) : Prop :=
  ∀ {l : ℕ}, l ≤ t → ∀ G : System (Finset.univ.erase s) V F l,
    (∀ v, v ≠ u → rows s T v ∈ G.space) → rows s T u ∈ G.space

def Stable [Fintype I] [Fintype J] (T : J → Table I V F) (q : ℕ) (S : I → Finset V) : Prop :=
  ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (l : ℕ), l < q → ∀ p : Fin l → Pattern I,
    Realizes (fun x => ∑ j, c j * g (T j x)) p ↔
    Realizes (restrictBox (fun x => ∑ j, c j * g (T j x)) S) p

end SliceCore.Block
