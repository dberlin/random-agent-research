module

public import DenseHCThin

@[expose] public section

namespace DenseHC.Factor
open scoped Classical

variable {V I : Type}

def Isolate (F : DGraph V) (v : V) := EndRow F v ∧ StartCol F v

/-- Move a single arc to an unused ordered pair of the same type. Endpoints of
the old arc may also occur in the remaining forest. -/
def move (F : DGraph V) (i j x y : V) : DGraph V :=
  fun u v => (F u v ∧ (u,v) ≠ (i,j)) ∨ (u,v) = (x,y)

structure Relocation (p : Labels V I) (F : DGraph V) (i j x y : V) : Prop where
  forest : Forest F
  old : F i j
  src : Isolate F x
  dst : Isolate F y
  ne : x ≠ y
  sameRow : p.row i = p.row x
  sameCol : p.col j = p.col y

namespace Relocation
variable {p : Labels V I} {F : DGraph V} {i j x y : V} (h : Relocation p F i j x y)
include h

theorem newForest : Forest (move F i j x y) := by
  constructor
  · constructor
    · rintro a b c (⟨hab,_⟩|hab) (⟨hac,_⟩|hac)
      · exact h.forest.row hab hac
      · exact (h.src.1 b ((Prod.mk.inj hac).1 ▸ hab)).elim
      · exact (h.src.1 c ((Prod.mk.inj hab).1 ▸ hac)).elim
      · exact congrArg Prod.snd (hab.trans hac.symm)
    · rintro a b c (⟨hab,_⟩|hab) (⟨hac,_⟩|hac)
      · exact h.forest.col hab hac
      · exact (h.dst.2 b ((Prod.mk.inj hac).2 ▸ hab)).elim
      · exact (h.dst.2 c ((Prod.mk.inj hab).2 ▸ hac)).elim
      · exact congrArg Prod.fst (hab.trans hac.symm)
  · intro P hp
    have ny : ¬ P y := by
      intro hy
      obtain ⟨a,he,_⟩ := hp _ hy
      rcases he with ⟨he,_⟩|he
      · exact h.dst.1 _ he
      · exact h.ne (congrArg Prod.fst he).symm
    apply h.forest.acyclic P
    intro a ha
    obtain ⟨b,he,hb⟩ := hp _ ha
    rcases he with ⟨he,_⟩|he
    · exact ⟨b,he,hb⟩
    · exact (ny ((Prod.mk.inj he).2 ▸ hb)).elim

theorem freshRow : i ≠ x := fun e => h.src.1 _ (e ▸ h.old)

theorem freshCol : j ≠ y := fun e => h.dst.2 _ (e ▸ h.old)

theorem end_change (a : V) : EndRow (move F i j x y) a ↔
    a = i ∨ (a ≠ x ∧ EndRow F a) := by
  constructor
  · intro he
    by_cases ai : a = i
    · exact Or.inl ai
    refine Or.inr ⟨fun ax => he y (Or.inr (Prod.ext ax rfl)), ?_⟩
    exact fun b hb => he b (Or.inl ⟨hb,fun e => ai (congrArg Prod.fst e)⟩)
  · rintro (rfl|⟨na,ha⟩) b (⟨he,ne⟩|he)
    · exact ne (Prod.ext rfl (h.forest.row he h.old))
    · exact h.freshRow (congrArg Prod.fst he)
    · exact ha _ he
    · exact na (congrArg Prod.fst he)

theorem start_change (a : V) : StartCol (move F i j x y) a ↔
    a = j ∨ (a ≠ y ∧ StartCol F a) := by
  constructor
  · intro he
    by_cases aj : a = j
    · exact Or.inl aj
    refine Or.inr ⟨fun ay => he x (Or.inr (Prod.ext rfl ay)), ?_⟩
    exact fun b hb => he b (Or.inl ⟨hb,fun e => aj (congrArg Prod.snd e)⟩)
  · rintro (rfl|⟨na,ha⟩) b (⟨he,ne⟩|he)
    · exact ne (Prod.ext (h.forest.col he h.old) rfl)
    · exact h.freshCol (congrArg Prod.snd he)
    · exact ha _ he
    · exact na (congrArg Prod.snd he)

omit h in
private theorem swap_count (X Y : V → Prop) (a b : V) (ne : a ≠ b)
    (left : ¬ X a) (right : X b) (hy : ∀ i, Y i ↔ i = a ∨ (i ≠ b ∧ X i))
    (r : V → I) (he : r a = r b) (k : I) :
    Nat.card {i // Y i ∧ r i = k} = Nat.card {i // X i ∧ r i = k} := by
  let e := Equiv.swap a b
  have hiff : ∀ i, Y i ∧ r i = k ↔ X (e i) ∧ r (e i) = k := by
    intro i
    rw [hy]
    by_cases ia : i = a
    · subst i; simp [e,right,he]
    by_cases ib : i = b
    · subst i; simp [e,ne.symm,left]
    simp [e,ia,ib,Equiv.swap_apply_of_ne_of_ne ia ib]
  exact Nat.card_congr (e.subtypeEquiv hiff)

theorem balanced (hb : Balanced p F) : Balanced p (move F i j x y) := by
  intro k
  have r := swap_count _ _ i x h.freshRow (fun hi => hi _ h.old) h.src.1 h.end_change
    p.row h.sameRow k
  have c := swap_count _ _ j y h.freshCol (fun hj => hj _ h.old) h.dst.2 h.start_change
    p.col h.sameCol k
  exact r.trans ((hb k).trans c.symm)

theorem arc_count : arcCount (move F i j x y) = arcCount F := by
  let a := (i,j)
  let b := (x,y)
  let e := Equiv.swap a b
  have ne : a ≠ b := fun he => h.freshRow (congrArg Prod.fst he)
  have hb : ¬ F b.1 b.2 := h.src.1 _
  have ha : F a.1 a.2 := h.old
  have eq : ∀ z : V × V, move F i j x y z.1 z.2 ↔ F (e z).1 (e z).2 := by
    intro z
    change (F z.1 z.2 ∧ z ≠ a) ∨ z = b ↔ _
    by_cases za : z = a
    · subst z; simp [e,ne,hb]
    by_cases zb : z = b
    · subst z; simp [e,ha]
    simp [e,za,zb,Equiv.swap_apply_of_ne_of_ne za zb]
  have perm : {z : V × V // move F i j x y z.1 z.2} ≃ {z : V × V // F z.1 z.2} :=
    e.subtypeEquiv eq
  exact congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr perm)

end Relocation
end DenseHC.Factor
