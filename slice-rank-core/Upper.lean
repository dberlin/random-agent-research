module

public import MinimalFactor
public import RowBound
public import Rectangular

@[expose] public section
namespace SliceCore
open Classical MvPolynomial
variable {I V F : Type} [Field F] [Fintype I] [Fintype V] {k : ℕ}

def bound (k r : ℕ) := Nat.choose (k+r-1) r

theorem words_card (k : ℕ) (I : Type) [Fintype I] :
    Fintype.card (Words k I) = bound k (Fintype.card I - 1) := by
  unfold Words bound
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]

/-- A single space contains every factor from every optimal decomposition. -/
theorem upper {T : (I → V) → F} (rank : HasRank T k) (s : I) :
    Module.finrank F (common T k s) ≤ bound k (Fintype.card I - 1) := by
  rw [← words_card]
  apply row_bound (generic k T s)
  intro p hp y hy
  induction hy using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨D, j, hj, rfl⟩ := hu
    exact minimal_kill rank D s p hp j hj
  | zero =>
    have hz : constVec (Vars k I V) (0 : V → F) = 0 := by ext; simp [constVec]
    rw [hz, dotProduct_zero]
  | add x y _ _ hx hy =>
    have e : constVec (Vars k I V) (x+y) = constVec _ x + constVec _ y := by
      ext; simp [constVec]
    rw [e, dotProduct_add, hx, hy, add_zero]
  | smul a x _ hx =>
    have e : constVec (Vars k I V) (a • x) = (C a : Poly k I V F) • constVec (Vars k I V) x := by
      ext; simp [constVec]
    rw [e, dotProduct_smul, hx, smul_zero]

/-- Rectangular form of Karam's Conjecture 17 with explicit binomial bound. -/
theorem common_spaces {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {T : (∀ i, A i) → F} (rank : Rect.HasRank T k) (s : I) :
    Module.finrank F (Rect.common T k s) ≤ bound k (Fintype.card I - 1) :=
  Rect.common_bound s (fun _ _ _ h => upper h s) rank

#print axioms upper
#print axioms common_spaces
end SliceCore
