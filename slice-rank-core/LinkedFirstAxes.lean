module
public import LinkedFirstMarks
public import LinkedNextData
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked.First
open Classical Finset PrimaryBuild

abbrev Axis := Option (Bool × Bool)
abbrev x : Axis := some (false,false)
abbrev y : Axis := some (false,true)
abbrev c : Axis := some (true,false)
abbrev d : Axis := some (true,true)
abbrev o : Axis := none
abbrev A : Finset Axis := {c,y,x}

def axes (U V W D O : Type) : Axis → Type
  | some (false,false) => U
  | some (false,true) => V
  | some (true,false) => W
  | some (true,true) => D
  | none => O

variable {U V W D O : Type}
instance [Fintype U] [Fintype V] [Fintype W] [Fintype D] [Fintype O] (i : Axis) :
    Fintype (axes U V W D O i) := by
  rcases i with _|⟨_|_,_|_⟩ <;> simp only [axes] <;> infer_instance
instance [Nonempty U] [Nonempty V] [Nonempty W] [Nonempty D] [Nonempty O] (i : Axis) :
    Nonempty (axes U V W D O i) := by
  rcases i with _|⟨_|_,_|_⟩ <;> simp only [axes] <;> infer_instance

def tuple (u : U) (v : V) (w : W) (z : D) (j : O) : ∀ i, axes U V W D O i
  | some (false,false) => u
  | some (false,true) => v
  | some (true,false) => w
  | some (true,true) => z
  | none => j

theorem active : insert d A = univ.erase o := by decide

abbrev t (k : ℕ) := k*k
abbrev B (k : ℕ) := Fin (t k + 1)
abbrev V₀ (k : ℕ) := Fin (t k + k)
abbrev C₀ (k : ℕ) := Fin (t k * k + 1)
abbrev X (k : ℕ) := V₀ k ⊕ Fin 2 ⊕ B k
abbrev Y (k : ℕ) := V₀ k ⊕ B k ⊕ B k
abbrev C (k : ℕ) := C₀ k ⊕ Fin (t k)
abbrev Last (k : ℕ) := Fin (t k * t k + 1)
abbrev P (k : ℕ) := (V₀ k × V₀ k × C₀ k) × Last k
abbrev Left (k : ℕ) := axes (V₀ k) (V₀ k) (C₀ k) Unit Unit
abbrev Right (k : ℕ) := axes (Fin 2) (B k) (Fin (t k)) Unit Unit
abbrev Space (k : ℕ) (O : Type) := axes (X k) (Y k) (C k) (Last k) O

variable {k : ℕ}
def good : X k × Y k → Prop
  | (.inl _,.inl _) => True
  | _ => False
abbrev Bad (k : ℕ) := {p : X k × Y k // ¬ good p}
abbrev Out (k s : ℕ) := Fin s × (P k ⊕ Bad k × Fin 1)

def left (j : O) : ∀ i, Left k i → Space k O i
  | some (false,false) => Sum.inl
  | some (false,true) => Sum.inl
  | some (true,false) => Sum.inl
  | some (true,true) => fun _ => (0 : Last k)
  | none => fun _ => j

def right (j : O) : ∀ i, Right k i → Space k O i
  | some (false,false) => fun z => .inr (.inl z)
  | some (false,true) => fun z => .inr (.inl z)
  | some (true,false) => Sum.inr
  | some (true,true) => fun _ => (0 : Last k)
  | none => fun _ => j

theorem left_inj (j : O) : ∀ i ∈ A, Function.Injective (left (k := k) j i) := by
  intro i hi; simp only [A,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl <;> exact Sum.inl_injective

theorem right_inj (j : O) : ∀ i ∈ A, Function.Injective (right (k := k) j i) := by
  intro i hi; simp only [A,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact Sum.inr_injective
  all_goals exact fun _ _ h => Sum.inl.inj (Sum.inr.inj h)

theorem sep (j : O) : ∀ i ∈ A, ∀ u v, left (k := k) j i u ≠ right j i v := by
  intro i hi; simp only [A,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl <;> intro _ _ h <;> cases h

theorem same (j : O) : ∀ i ∉ A, ∀ u v, left (k := k) j i u = right j i v := by
  rintro (_|⟨_|_,_|_⟩) hi <;> first | exact fun _ _ => rfl | exact (hi (by decide)).elim

def letter : Last k ↪ Space k O d := Function.Embedding.refl _

/-- The doubly starred pairs can cover both tail alphabets independently. -/
theorem labels (hk : 2 ≤ k) : ∃ (u : B k × B k → C k) (v : B k × B k → Last k),
    Function.Surjective u ∧ Function.Surjective v := by
  have bound : k ≤ t k := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨e⟩ : Nonempty (C k ↪ B k × B k) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [C,C₀,B,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left (t k) bound]
  obtain ⟨f⟩ : Nonempty (Last k ↪ B k × B k) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Last,B,Fintype.card_prod,Fintype.card_fin]; nlinarith
  exact ⟨Function.invFun e,Function.invFun f,(Function.leftInverse_invFun e.injective).surjective,
    (Function.leftInverse_invFun f.injective).surjective⟩

structure Lab (k : ℕ) where
  u : B k × B k → C k
  v : B k × B k → Last k
  ontoC : Function.Surjective u
  ontoD : Function.Surjective v

namespace Lab
variable (L : Lab k) (j : O)

def data : X k × Y k → C k × Last k
  | (.inr (.inr s),.inr (.inr r)) => (L.u (s,r),L.v (s,r))
  | _ => (.inl 0,0)

def mark (p : Bad k) (_ : Fin 1) : ∀ i, Space k O i :=
  tuple p.val.1 p.val.2 (L.data p.val).1 (L.data p.val).2 j

def star (p : B k × B k) : Bad k := ⟨(.inr (.inr p.1),.inr (.inr p.2)),by simp [good]⟩

def guard : Guard (Space k O) x y c o 1 where
  ab := by decide
  ac := by decide
  bc := by decide
  ao := by decide
  bo := by decide
  co := by decide
  pos := Nat.one_pos
  good := good
  mark := L.mark j
  pair := fun _ _ => rfl
  inj := fun _ _ _ _ => Subsingleton.elim _ _
  hit := by
    rintro (_|⟨_|_,_|_⟩) hx hy ho w
    · exact (ho rfl).elim
    · exact (hx rfl).elim
    · exact (hy rfl).elim
    · obtain ⟨⟨s,r⟩,h⟩ := L.ontoC w; exact ⟨star (s,r),0,h⟩
    · obtain ⟨⟨s,r⟩,h⟩ := L.ontoD w; exact ⟨star (s,r),0,h⟩
end Lab

#check labels
#print axioms labels
#check Lab.guard
#print axioms Lab.guard
end SliceCore.Block.Joint.TwoList.Linked.First
