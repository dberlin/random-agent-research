module

public import TargetRows
public import WalshBit
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace Noise
noncomputable section
open Finset
open scoped Classical

abbrev Vars (t q a d : ℕ) := Fin t ⊕ Tail q a d
abbrev Point (t q a d : ℕ) := Cube (Vars t q a d)
abbrev Cell (a d : ℕ) := Bits a × Bits d

variable {t q a d : ℕ}

theorem var_card (t q a d : ℕ) : Fintype.card (Vars t q a d) = t + (3*q+5+a+d) := by
  simp [Vars, Tail]; omega

theorem bits_card (a : ℕ) : Fintype.card (Bits a) = 2^a := by simp [Bits]

def row (t q : ℕ) (e : Bool) (z : Cell a d) : Point t q a d :=
  Sum.elim (fun _ => false) (tailRow (fun _ => false) false (fun _ => false) e z.1 z.2)

def flag (u : Point t q a d) : Bool := u (.inr (.inr (.inr (.inr (.inl ())))))

def cell (u : Point t q a d) : Cell a d :=
  (fun j => u (.inr (.inr (.inr (.inr (.inr (.inl j)))))),
   fun j => u (.inr (.inr (.inr (.inr (.inr (.inr j)))))) )

@[simp] theorem flag_row (e : Bool) (z : Cell a d) : flag (row t q e z) = e := rfl
@[simp] theorem cell_row (e : Bool) (z : Cell a d) : cell (row t q e z) = z := rfl

/-- One complete dyadic prefix: selector, padding, switch and hard input all zero. -/
def front (t q a d : ℕ) : Finset (Point t q a d) :=
  (univ : Finset (Cell a d)).image (row t q false) ∪ univ.image (row t q true)

@[simp] theorem row_front (e : Bool) (z : Cell a d) : row t q e z ∈ front t q a d := by
  cases e
  · exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))

def alice (P : Finset (Cell a d)) (X : Bits a → Bool) (u : Point t q a d) : Bool :=
  if flag u then decide (cell u ∈ P) else X (cell u).1

def liftTail (t : ℕ) (f : Cube (Tail q a d) → Bool) (u : Point t q a d) :=
  f (fun j => u (.inr j))

def table (t : ℕ) (P : Finset (Cell a d)) (X : Bits a → Bool)
    (f : Cube (Tail q a d) → Bool) (u : Point t q a d) : Bool :=
  if u ∈ front t q a d then alice P X u else liftTail t f u

def misses (X : Bits a → Bool) (i : Bits a) := dist univ X (walshBit i)

theorem table_cost (t : ℕ) (P : Finset (Cell a d)) (X : Bits a → Bool) (i : Bits a)
    (f : Cube (Tail q a d) → Bool)
    (hf : ∀ e x rep, f (tailRow (fun _ => false) false (fun _ => false) e x rep) =
        if e then false else walshBit i x) :
    dist univ (table t P X f) (liftTail t f) = P.card + misses X i * 2^d := by
  let A := univ.filter fun j => X j ≠ walshBit i j
  let B := A ×ˢ (univ : Finset (Bits d))
  have h₀ (z : Cell a d) : table t P X f (row t q false z) ≠ liftTail t f (row t q false z) ↔ z ∈ B := by
    have he : liftTail t f (row t q false z) = walshBit i z.1 := hf false z.1 z.2
    simp [table,alice,he,B,A]
  have h₁ (z : Cell a d) : table t P X f (row t q true z) ≠ liftTail t f (row t q true z) ↔ z ∈ P := by
    have he : liftTail t f (row t q true z) = false := hf true z.1 z.2
    simp [table,alice,he]
    exact decide_eq_true_iff
  have eq : (univ.filter fun u => table t P X f u ≠ liftTail t f u) =
      P.image (row t q true) ∪ B.image (row t q false) := by
    ext u
    rw [mem_filter,mem_union]
    constructor
    · rintro ⟨_,hne⟩
      have hu : u ∈ front t q a d := by
        by_contra h
        exact hne (by simp [table,h])
      rcases mem_union.mp hu with h|h
      · obtain ⟨z,_,rfl⟩ := mem_image.mp h
        exact Or.inr (mem_image_of_mem _ ((h₀ z).mp hne))
      · obtain ⟨z,_,rfl⟩ := mem_image.mp h
        exact Or.inl (mem_image_of_mem _ ((h₁ z).mp hne))
    · intro h
      refine ⟨mem_univ _,?_⟩
      rcases h with h|h
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
        exact (h₁ z).mpr hz
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
        exact (h₀ z).mpr hz
  have hd : Disjoint (P.image (row t q true)) (B.image (row t q false)) := by
    apply disjoint_left.mpr
    intro u h k
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    obtain ⟨y,_,ey⟩ := mem_image.mp k
    exact Bool.false_ne_true (congrArg flag ey)
  have inj (e : Bool) : Function.Injective (row (a := a) (d := d) t q e) :=
    fun _ _ h => congrArg cell h
  rw [dist,eq,card_union_of_disjoint hd,card_image_of_injective _ (inj _),
    card_image_of_injective _ (inj _),card_product,card_univ,bits_card]
  rfl

/-- A candidate with few errors agrees on a whole nonzero selector slice. -/
theorem exact_slice {r : ℕ} (h : r < 2^t) (P : Finset (Cell a d)) (X : Bits a → Bool)
    (f : Cube (Tail q a d) → Bool) (g : Point t q a d → Bool)
    (he : dist univ (table t P X f) g < r) :
    ∃ u : Bits t, (fun v => g (Sum.elim u v)) = f := by
  let bad := univ.filter fun z => table t P X f z ≠ g z
  let sel : Point t q a d → Bits t := fun z k => z (.inl k)
  let zero : Bits t := fun _ => false
  have hbad : bad.card < r := he
  have hs : (insert zero (bad.image sel)).card < (univ : Finset (Bits t)).card := by
    rw [card_univ,bits_card]
    exact (card_insert_le _ _).trans_lt (by have := card_image_le (s := bad) (f := sel); omega)
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card hs
  refine ⟨u,?_⟩
  funext v
  have hn : Sum.elim u v ∉ front t q a d := by
    intro hz
    apply hu
    apply mem_insert.mpr
    left
    rcases mem_union.mp hz with h'|h' <;> obtain ⟨z,_,e⟩ := mem_image.mp h' <;> exact congrArg sel e.symm
  symm
  by_contra hne
  have hb : Sum.elim u v ∈ bad := mem_filter.mpr ⟨mem_univ _,by rw [table,ite_eq_right hn]; exact hne⟩
  exact hu (mem_insert_of_mem (mem_image_of_mem sel hb))

theorem cut_run {S : Type} (M : Machine (Point t q a d) S)
    (l r : List (Point t q a d)) (hl : l.toFinset = front t q a d)
    (hr : ∀ u ∈ r, u ∉ front t q a d) (P : Finset (Cell a d)) (X : Bits a → Bool)
    (f : Cube (Tail q a d) → Bool) :
    M.run (l ++ r) (table t P X f) = M.report
      (r.foldl (fun z u => M.step z u (liftTail t f u))
        (l.foldl (fun z u => M.step z u (alice P X u)) M.start)) := by
  unfold Machine.run
  rw [List.foldl_append]
  have replace (L : List (Point t q a d)) (f₁ f₂ : Point t q a d → Bool)
      (h : ∀ u ∈ L, f₁ u = f₂ u) (s : S) :
      L.foldl (fun z u => M.step z u (f₁ u)) s = L.foldl (fun z u => M.step z u (f₂ u)) s := by
    induction L generalizing s with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,List.foldl_cons,h x (by simp)]
      exact ih (fun u hu => h u (by simp [hu])) _
  rw [replace l (table t P X f) (alice P X) (by
    intro u hu
    exact ite_eq_left (show u ∈ front t q a d by rw [← hl]; exact List.mem_toFinset.mpr hu))]
  rw [replace r (table t P X f) (liftTail t f) (fun u hu => ite_eq_right (hr u hu))]

end
end Noise
