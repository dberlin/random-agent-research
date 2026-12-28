module

public import PowerMatchData
public import Mathlib.Data.Fintype.CardEmbedding

/-! The complete graph example of Theorem 33. Passive axes share the
same n labels. Every active label carries both an axis and an injection. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Prescribed.Matching
open Classical Finset

variable {I : Type} {X : I → Type} {n : ℕ} {A : Finset I}

abbrev Key (A : Finset I) (n : ℕ) := PassiveAxis A ↪ Fin n
abbrev Labels (A : Finset I) (n : ℕ) := Sum (↥A × Key A n) (Fin n)

variable (u : ∀ i : A, X i.val ≃ Key A n) (v : ∀ i : PassiveAxis A, X i.val ≃ Fin n)

def row (p : Key A n) (j : PassiveAxis A) := (v j).symm (p j)
def mark (p : Key A n) (i : A) := (u i).symm p

def label (i : I) (x : X i) : Labels A n :=
  if h : i ∈ A then Sum.inl (⟨i,h⟩,u ⟨i,h⟩ x) else Sum.inr (v ⟨i,h⟩ x)

@[simp] theorem active (i : A) (x : X i.val) :
    label u v i.val x = Sum.inl (i,u i x) := by simp [label,i.property]

@[simp] theorem passive (j : PassiveAxis A) (x : X j.val) :
    label u v j.val x = Sum.inr (v j x) := by simp [label,j.property]

theorem injective (i : I) : Function.Injective (label u v i) := by
  intro x y e
  unfold label at e
  split at e
  · exact (u _).injective (congrArg Prod.snd (Sum.inl.inj e))
  · exact (v _).injective (Sum.inr.inj e)

theorem row_inj : Function.Injective (row v) := by
  intro p q eq
  exact Function.Embedding.ext (fun i => (v i).symm.injective (congrFun eq i))

theorem row_valid (p : Key A n) (x : ∀ i : A, X i.val) :
    Valid (⊤ : SimpleGraph I).Adj (label u v) (join A (row v p) x) := by
  intro i j edge eq
  apply (show i ≠ j from edge)
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
  · simp only [label,dite_eq_left hi,dite_eq_left hj,Sum.inl.injEq,Prod.mk.injEq] at eq
    exact congrArg Subtype.val eq.1
  · simp [label,hi,hj] at eq
  · simp [label,hi,hj] at eq
  · have same : p ⟨i,hi⟩ = p ⟨j,hj⟩ := by simpa [label,join,hi,hj,row] using eq
    exact congrArg Subtype.val (p.injective same)

variable (F : Type) [Field F]

def tensor (x : ∀ i, X i) : F :=
  if ∃ p : Key A n, (fun j : PassiveAxis A => x j.val) = row v p ∧
    (fun i : A => x i.val) = mark u p then 1 else 0

theorem at_row (r : ∀ j : PassiveAxis A, X j.val) (x : ∀ i : A, X i.val) :
    curry A (tensor u v F) r x = if ∃ p : Key A n, r = row v p ∧ x = mark u p then 1 else 0 := by
  simp only [curry,tensor,join_active,join_passive]

def data : Marking A (tensor u v F) ⊤ (label u v) (Key A n) where
  row := row v
  mark := mark u
  fresh i := (u i).symm.injective
  valid := row_valid u v
  spike p x := by simp [at_row,(row_inj v).eq_iff]
  support r x nz := by
    rw [at_row] at nz
    split at nz
    · rename_i h
      obtain ⟨p,hp,_⟩ := h
      exact ⟨p,hp⟩
    · exact (nz rfl).elim

variable [Fintype I] [∀ i, Fintype (X i)]

theorem completion (ha : A.Nonempty) :
    completionRank A (tensor u v F) ⊤ (label u v) ha = n.descFactorial (Fintype.card (PassiveAxis A)) := by
  rw [(data u v F).completion ha,Fintype.card_embedding_eq,Fintype.card_fin]

#print axioms injective
#print axioms completion
end SliceCore.TensorTransport.Power.Prescribed.Matching
