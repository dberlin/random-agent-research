module

public import DenseHCHeadline
public import DenseHCUniform
public import DenseHCPad

@[expose] public section

namespace DenseHC.Join
open Sum
variable {H U A : Type}

/-- A spanning path is a tour after adding one unrestricted connector. -/
def hub (G : DGraph H) : DGraph (Pad.Added H)
  | inl i, inl j => G i j
  | inr _, inr _ => False
  | _, _ => True

def HasPath (G : DGraph H) := Hamiltonian (hub G)

abbrev Small (H U : Type) := H ⊕ U
abbrev Big (H U : Type) := Pad.Added (Small H U)
abbrev V (H U : Type) := H ⊕ (Small H U ⊕ Big H U)
abbrev old (i : H) : V H U := inl i
abbrev low (s : Small H U) : V H U := inr (inl s)
abbrev high (t : Big H U) : V H U := inr (inr t)

/-- Extend a row by zero outside the designated vertices of the large shore. -/
def mark (r : H → Prop) : Big H U → Prop
  | inl (inl j) => r j
  | inl (inr _) => False
  | inr _ => False

def missing (R : DGraph H) (t : Big H U) (i : H) := mark (R i) t

/-- Exchange the crossed reference joins for an internal copy of R. -/
def complete (R G : DGraph H) : DGraph (V H U)
  | inl i, inl j => G i j
  | inl i, inr (inr t) => ¬missing R t i
  | inr (inr t), inl i => ¬missing R t i
  | inr (inl _), inr (inr _) => True
  | inr (inr _), inr (inl _) => True
  | inr (inr t), inr (inr u) => mark (missing R t) u
  | _, _ => False

def Sym (G : DGraph H) := ∀ i j, G i j → G j i

theorem symm {R G : DGraph H} (hr : Sym R) (hg : Sym G) : Sym (complete (U := U) R G) := by
  rintro (i|(s|t)) (j|(u|v)) he
  · exact hg _ _ he
  · exact he
  · exact he
  · exact he
  · exact he
  · exact he
  · exact he
  · exact he
  · rcases t with (i|i)|i <;> rcases v with (j|j)|j <;>
      first | exact hr _ _ he | exact False.elim he

theorem simple {R G : DGraph H} (hr : ∀ i, ¬R i i) (hg : ∀ i, ¬G i i) :
    ∀ i, ¬complete (U := U) R G i i := by
  rintro (i|(s|((j|u)|t)))
  · exact hg i
  · exact id
  · exact hr j
  · exact id
  · exact id

theorem literal {G : (A → Bool) → DGraph H} (R : DGraph H)
    (h : ∀ i j, LocalBit (fun x => G x i j)) (i j : V H U) :
    LocalBit (fun x => complete R (G x) i j) := by
  rcases i with i|(i|i) <;> rcases j with j|(j|j) <;> first | exact h i j | exact local_const _

/-- Any two vertices losing a join to the same designated vertex are independent. -/
def Compatible (R G : DGraph H) := ∀ i j k, R i k → R j k → ¬G i j

theorem independent {R G : DGraph H} (h : Compatible R G) (t : Big H U) (i j : H)
    (hi : missing R t i) (hj : missing R t j) : ¬G i j := by
  rcases t with (k|k)|k
  · exact h i j k hi hj
  · exact False.elim hi
  · exact False.elim hi

end DenseHC.Join
