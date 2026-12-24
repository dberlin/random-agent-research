module

public import Separators
public import Selection

@[expose] public section
namespace MonoidRestrictions.Components
open Finset ImageLoops Separators SymmetricPeriods.Run
noncomputable section

/-- A fixed gap or a gap containing all occurrences of one site in a parent.
    The following separator is included in the transition, not the gap. -/
structure Step (I M : Type) where
  owner : Option I
  gap : Bool → M
  next : M

variable {I M : Type} [Monoid M] [Fintype M] [DecidableEq M]

def Tested : M → List (Step I M) → Prop
  | _, [] => True
  | a, s :: l => (∀ b, ∃ u v : M,
      rank a ≤ rank (u*a*s.gap b*s.next*v) ∧ rank s.next ≤ rank (u*a*s.gap b*s.next*v)) ∧
      Tested s.next l

private theorem step_edge {a c m : M} {e : ↥(im a) ≃ ↥(im c)} (he : Acts e m) : Edge a c := by
  refine ⟨m,?_,?_⟩
  · rw [← advance]
    apply Finset.ext
    intro x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      rw [← he ⟨y,hy⟩]
      exact (e ⟨y,hy⟩).property
    · intro hx
      obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
      exact mem_image.mpr ⟨y.val,y.property,(he y).symm.trans (congrArg Subtype.val hy)⟩
  · simpa only [rank,Fintype.card_coe] using Fintype.card_congr e

private theorem maps {a : M} {s : Step I M} {l : List (Step I M)} (h : Tested a (s :: l))
    (b : Bool) : ∃ e : ↥(im a) ≃ ↥(im s.next), Acts e (s.gap b * s.next) := by
  obtain ⟨u,v,left,right⟩ := h.1 b
  exact bridge _ _ _ u v left right

theorem linked {a : M} {l : List (Step I M)} (h : Tested a l) : Linked a (l.map Step.next) := by
  induction l generalizing a with
  | nil => trivial
  | cons s l ih =>
    obtain ⟨_,he⟩ := maps h false
    exact ⟨step_edge he, ih h.2⟩

private def start (a : M) : Frame (im a) (im a) :=
  ⟨Equiv.refl _,⟨1,fun x => (mul_one x.val).symm⟩,⟨1,fun x => (mul_one x.val).symm⟩⟩

private def advanceFrame {a c : M} {O : Finset M} (u : Frame O (im a))
    (e : ↥(im a) ≃ ↥(im c)) (he : Realized e) (same : fuel a = fuel c)
    (edge : Edge a c) : Frame O (im c) := by
  refine ⟨u.out.trans e,u.forward.trans he,?_⟩
  obtain ⟨r,hr⟩ := same_component edge same
  exact (return_inverse he hr).trans u.back

abbrev Slots (I : Type) (O : Finset M) := List (Slot I (loops O))

structure Block (I M : Type) [Monoid M] where
  origin : Finset M
  slots : Slots I origin

def sites {O : Finset M} (w : Slots I O) : List I := (changes w).map Prod.fst

def used (b : Block I M) := sites b.slots

variable [DecidableEq I]

def enabled (B : Finset I) : Option I → Bool
  | none => false
  | some i => decide (i ∈ B)

def eval (B : Finset I) : List (Step I M) → M
  | [] => 1
  | s :: l => s.gap (enabled B s.owner) * s.next * eval B l

def Agrees (blocks : List (Block I M)) (B C : Finset I) :=
  ∀ r ∈ blocks, value B r.slots = value C r.slots

private def slot {O : Finset M} (i : Option I) (z : Bool → loops O) : Slot I (loops O) :=
  match i with
  | none => .fixed (z false)
  | some j => .switch j (z false) (z true)

omit [Fintype M] [DecidableEq M] in
private theorem slot_val {O : Finset M} (i : Option I) (z : Bool → loops O)
    (w : Slots I O) (B : Finset I) : value B (slot i z :: w) = z (enabled B i) * value B w := by
  cases i with
  | none => rfl
  | some j => by_cases h : j ∈ B <;> simp [slot,enabled,value,h]

omit [Fintype M] [DecidableEq M] [DecidableEq I] in
private theorem slot_sites {O : Finset M} (i : Option I) (z : Bool → loops O)
    (w : Slots I O) : sites (slot i z :: w) = i.toList ++ sites w := by
  cases i <;> rfl

omit [Fintype M] [DecidableEq M] in
private theorem move {O A D : Finset M} (u : Frame O A) (v : Frame O D)
    {m : M} (e : A ≃ D) (h : Acts e m) (x : O) :
    (v.out ((label u v e h).val.symm x)).val = (u.out x).val * m := by
  change (v.out (v.out.symm (e (u.out x)))).val = _
  rw [v.out.apply_symm_apply,h]

/-- Compare the actual endpoint, allowing the two inputs to enter the
    current run at different states. This is needed when its first factor
    changes but the complete run product agrees. -/
private theorem splitRuns {a : M} {l : List (Step I M)} (h : Tested a l)
    {O : Finset M} (u : Frame O (im a)) :
    ∃ (w : Slots I O) (rs : List (Block I M)) (pins : Finset I),
      rs.length + 1 = runs a (l.map Step.next) ∧ pins.card ≤ rs.length ∧
      (sites w ++ rs.flatMap used).Sublist (l.flatMap fun s => s.owner.toList) ∧
      ∀ B C : Finset I, Disjoint B pins → Disjoint C pins → Agrees rs B C →
        ∀ x y : O, (value B w).val.symm x = (value C w).val.symm y →
          (u.out x).val * eval B l = (u.out y).val * eval C l := by
  induction l generalizing a O with
  | nil =>
    refine ⟨[],[],∅,rfl,le_rfl,List.Sublist.refl _,?_⟩
    intro B C _ _ _ x y eq
    change x = y at eq
    rw [eq,eval,eval]
  | cons s l ih =>
    choose e he using maps h
    have edge := step_edge (he false)
    by_cases same : fuel a = fuel s.next
    · let v := advanceFrame u (e false) ⟨_,he false⟩ same edge
      let z := fun b => label u v (e b) (he b)
      obtain ⟨w,rs,pins,len,cap,sub,dec⟩ := ih h.2 v
      refine ⟨slot s.owner z :: w,rs,pins,?_,cap,?_,?_⟩
      · simpa only [List.map_cons,runs,ite_eq_left same,zero_add] using len
      · rw [slot_sites,List.append_assoc,List.flatMap_cons]
        exact sub.append_left _
      intro B C hB hC agree x y eq
      rw [slot_val,slot_val] at eq
      have tail := dec B C hB hC agree ((z (enabled B s.owner)).val.symm x)
        ((z (enabled C s.owner)).val.symm y) eq
      unfold z at tail
      rw [move,move,mul_assoc,mul_assoc (u.out y).val] at tail
      exact tail
    · obtain ⟨w,rs,pins,len,cap,sub,dec⟩ := ih h.2 (start s.next)
      let r : Block I M := ⟨_,w⟩
      let banned := s.owner.toList.toFinset ∪ pins
      refine ⟨[],r :: rs,banned,?_,?_,?_,?_⟩
      · rw [List.map_cons,runs,ite_eq_right same,List.length_cons]; omega
      · have one : s.owner.toList.toFinset.card ≤ 1 := by cases s.owner <;> simp
        exact (card_union_le _ _).trans (by rw [List.length_cons]; omega)
      · rw [List.flatMap_cons,List.flatMap_cons]
        exact sub.trans (List.sublist_append_right _ _)
      intro B C hB hC agree x y eq
      change x = y at eq
      subst y
      have off (D : Finset I) (hd : Disjoint D banned) : enabled D s.owner = false := by
        cases hx : s.owner with
        | none => rfl
        | some i =>
          have out : i ∉ D := fun hi => disjoint_left.mp hd hi (mem_union_left _ (by simp [hx]))
          simp [enabled,out]
      have head : value B w = value C w := agree r List.mem_cons_self
      have tail := dec B C (hB.mono_right subset_union_right) (hC.mono_right subset_union_right)
        (fun t ht => agree t (List.mem_cons_of_mem _ ht)) (e false (u.out x)) (e false (u.out x))
        (by rw [head])
      change (e false (u.out x)).val * eval B l = (e false (u.out x)).val * eval C l at tail
      rw [he, mul_assoc,mul_assoc (u.out x).val] at tail
      rw [eval,eval,off B hB,off C hC]
      exact tail

/-- A parent needs at most |M| groups and strictly fewer global pins.
    No variable transition is duplicated, including at a component change. -/
theorem compile {a : M} {l : List (Step I M)} (h : Tested a l) :
    ∃ (rs : List (Block I M)) (pins : Finset I),
      rs.length ≤ Fintype.card M ∧ pins.card < rs.length ∧
      (rs.flatMap used).Sublist (l.flatMap fun s => s.owner.toList) ∧
      ∀ B C : Finset I, Disjoint B pins → Disjoint C pins → Agrees rs B C →
        ∀ x ∈ im a, x * eval B l = x * eval C l := by
  obtain ⟨w,rs,pins,len,cap,sub,dec⟩ := splitRuns h (start a)
  refine ⟨⟨_,w⟩ :: rs,pins,?_,?_,sub,?_⟩
  · rw [List.length_cons,len]; exact run_bound (linked h)
  · simpa only [List.length_cons,Nat.lt_succ_iff] using cap
  intro B C hB hC agree x hx
  have head : value B w = value C w := agree _ List.mem_cons_self
  exact dec B C hB hC (fun t ht => agree t (List.mem_cons_of_mem _ ht)) ⟨x,hx⟩ ⟨x,hx⟩ (by rw [head])

end
end MonoidRestrictions.Components
