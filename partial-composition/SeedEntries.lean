module

public import TermTransfer

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Seed
open Finset
open scoped Classical
variable {I J S : Type} {m : ℕ}

abbrev Entry (select : S → Cube J) := {p : S × J // select p.1 p.2 = true}

def seedTerm (F : J → Finset (I × Bool)) (select : S → Cube J) (code : S ↪ Cube (Fin m))
    (e : Entry select) : Finset ((I ⊕ Fin m) × Bool) :=
  (F e.val.2).image (fun t => (Sum.inl t.1,t.2)) ∪
  univ.image (fun i => (Sum.inr i,code e.val.1 i))

lemma width {F : J → Finset (I × Bool)} {w : ℕ} (hw : ∀ i, (F i).card ≤ w)
    (select : S → Cube J) (code : S ↪ Cube (Fin m)) (e : Entry select) :
    (seedTerm F select code e).card ≤ w+m := by
  refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (hw _)) ?_)
  exact card_image_le.trans (by rw [card_univ,Fintype.card_fin])

variable [Fintype I] [Fintype J] [Fintype S] (F : J → Finset (I × Bool)) (select : S → Cube J)
  (code : S ↪ Cube (Fin m)) (color : S → Cube J)

lemma valid_entry (e : Entry select) (z : Cube (I ⊕ Fin m)) :
    e ∈ live (seedTerm F select code) z ↔
      (fun i => z (Sum.inr i)) = code e.val.1 ∧ e.val.2 ∈ live F (fun i => z (Sum.inl i)) := by
  simp only [live,mem_filter,mem_univ,true_and,seedTerm,forall_mem_union,forall_mem_image]
  exact ⟨fun h => ⟨funext (fun i => @h.2 i trivial),h.1⟩,
    fun h => ⟨h.2,fun {i} _ => congrFun h.1 i⟩⟩

def expanded : Promise (Cube (I ⊕ Fin m)) :=
  colored (live (seedTerm F select code)) (fun _ => true) (fun e => color e.val.1 e.val.2)

lemma invalid (z : Cube (I ⊕ Fin m)) (h : ∀ s, (fun i => z (Sum.inr i)) ≠ code s) :
    expanded F select code color z = none := by
  have nil : live (seedTerm F select code) z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun e he => h e.val.1 ((valid_entry F select code e z).mp he).1
  simp [expanded,colored,nil,hits]

lemma fixed_color (s : S) (x : Cube I) {i : J} (h : hits (live F x) (select s) = {i}) :
    expanded F select code color (Sum.elim x (code s)) = some (color s i) := by
  have mem : i ∈ hits (live F x) (select s) := by rw [h]; exact mem_singleton_self _
  obtain ⟨hi,yes⟩ := mem_filter.mp mem
  let single : Entry select := ⟨(s,i),yes⟩
  have one : hits (live (seedTerm F select code) (Sum.elim x (code s))) (fun _ => true) = {single} := by
    ext e
    rw [hits,mem_filter,valid_entry,mem_singleton]
    constructor
    · rintro ⟨⟨seed,active⟩,_⟩
      have same : s = e.val.1 := code.injective seed
      have present : e.val.2 ∈ hits (live F x) (select s) :=
        mem_filter.mpr ⟨active,by rw [same]; exact e.property⟩
      rw [h,mem_singleton] at present
      exact Subtype.ext (Prod.ext same.symm present)
    · rintro rfl
      exact ⟨⟨rfl,hi⟩,rfl⟩
  exact colored_unique one (fun e => color e.val.1 e.val.2)

end PartialComposition.Isolation.Seed
