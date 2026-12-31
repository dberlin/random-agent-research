module

public import DenseHCForestEdit
public import DenseHCRich

@[expose] public section

namespace DenseHC.Factor
open scoped Classical
open Finset

variable {V I : Type}

def transpose (F : DGraph V) : DGraph V := fun i j => F j i

def Labels.swap (p : Labels V I) : Labels V I := ⟨p.col,p.row⟩

noncomputable def errors (f g : V → I) := size fun i => f i ≠ g i

noncomputable def changes (p q : Labels V I) := errors p.row q.row + errors p.col q.col

theorem errors_nonneg (f g : V → I) : 0 ≤ errors f g := size_nonneg _

theorem errors_symm (f g : V → I) : errors f g = errors g f := size_eq fun _ => ne_comm

theorem changes_nonneg (p q : Labels V I) : 0 ≤ changes p q :=
  add_nonneg (errors_nonneg _ _) (errors_nonneg _ _)

theorem changes_swap (p q : Labels V I) : changes p.swap q.swap = changes p q := add_comm _ _

theorem transpose_size (F : DGraph V) : arcCount (transpose F) = arcCount F := by
  let swap : {e : V × V // transpose F e.1 e.2} ≃ {e : V × V // F e.1 e.2} :=
    ⟨fun e => ⟨e.val.swap,e.2⟩,fun e => ⟨e.val.swap,e.2⟩,fun _ => rfl,fun _ => rfl⟩
  exact congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr swap)

variable {G F : DGraph V} {p q : Labels V I}

theorem Balanced.swap (h : Balanced p F) : Balanced p.swap (transpose F) := fun a => (h a).symm

theorem Wired.swap (h : Wired p F) : Wired p.swap (transpose F) :=
  fun P L along ends starts => h P L (fun i j e => (along j i e).symm) starts ends

theorem Contains.transpose (h : Contains G F) : Contains (transpose G) (transpose F) :=
  fun _ _ e => h _ _ e

variable [Fintype V]

theorem Forest.transpose (h : Forest F) : Forest (transpose F) := by
  refine ⟨⟨fun e g => h.col e g,fun e g => h.row e g⟩,?_⟩
  intro P prev
  let X := Subtype P
  have ex : ∀ i : X, ∃ j : X, F j i := by
    intro i
    obtain ⟨j,e,hj⟩ := prev i i.2
    exact ⟨⟨j,hj⟩,e⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro i j he
    exact Subtype.ext (h.row (show F (f j) i from he ▸ hf i) (hf j))
  have surj := Finite.surjective_of_injective inj
  apply h.acyclic P
  intro i hi
  obtain ⟨j,hj⟩ := surj ⟨i,hi⟩
  have e := hf j
  rw [hj] at e
  exact ⟨j,e,j.2⟩

theorem errors_triangle (f g h : V → I) : errors f h ≤ errors f g + errors g h :=
  size_union_le fun _ ne => or_iff_not_imp_left.mpr fun e e' =>
    ne ((Classical.byContradiction e).trans e')

theorem changes_triangle (p q r : Labels V I) : changes p r ≤ changes p q + changes q r := by
  unfold changes
  linarith only [errors_triangle p.row q.row r.row,errors_triangle p.col q.col r.col]

theorem size_wrong (p q : Labels V I) :
    size (fun i => p.row i ≠ q.row i ∨ p.col i ≠ q.col i) ≤ changes p q :=
  size_union_le fun _ h => h

/-- Two fresh helpers of the same intrinsic type suffice. One is used and
one remains a singleton, which dynamically protects the necessary wire. -/
theorem duplicate_helper [Fintype I] (p q : Labels V I) (F : DGraph V) (X : V → Prop)
    (large : 2 * arcCount F + changes p q + Fintype.card (I × I) < size X) :
    ∃ x y, x ≠ y ∧ X x ∧ Isolate F x ∧ p.row x = q.row x ∧ p.col x = q.col x ∧
      Isolate F y ∧ p.row y = q.row y ∧ q.row x = q.row y ∧ q.col x = q.col y := by
  let Good := fun i => X i ∧ Isolate F i ∧ p.row i = q.row i ∧ p.col i = q.col i
  let Bad := fun i => p.row i ≠ q.row i ∨ p.col i ≠ q.col i
  have upper : size X ≤ size Good + size (fun i => ¬ Isolate F i ∨ Bad i) := by
    apply size_union_le
    intro i hi
    by_cases a : Isolate F i
    · by_cases b : Bad i
      · exact Or.inr (Or.inr b)
      · simp only [Bad,not_or,not_not] at b
        exact Or.inl ⟨hi,a,b⟩
    · exact Or.inr (Or.inl a)
  have le : size (fun i => ¬ Isolate F i ∨ Bad i) ≤
      size (fun i => ¬ EndRow F i) + size (fun i => ¬ StartCol F i) + changes p q := by
    refine le_trans (size_union_le (Y := fun i => ¬ Isolate F i) (Z := Bad) (fun _ e => e))
      (add_le_add ?_ (size_wrong p q))
    apply size_union_le
    intro i hi
    exact or_iff_not_imp_left.mpr fun e c => hi ⟨Classical.byContradiction e,c⟩
  let f := fun i : Subtype Good => (q.row i.val,q.col i.val)
  have notinj : ¬ Function.Injective f := by
    intro inj
    have card := Nat.card_le_card_of_injective f inj
    rw [Nat.card_eq_fintype_card (α := I × I)] at card
    have small : size Good ≤ Fintype.card (I × I) := Nat.cast_le.mpr card
    linarith [occupied_rows F,occupied_cols F]
  by_contra hn
  apply notinj
  intro x y eq
  exact Classical.byContradiction fun ne =>
    hn ⟨x,y,fun h => ne (Subtype.ext h),x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2,
      y.2.2.1,y.2.2.2.1,Prod.mk.inj eq⟩

end DenseHC.Factor
