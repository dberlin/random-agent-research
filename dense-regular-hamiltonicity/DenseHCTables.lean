module

public import DenseHCPaid

@[expose] public section

namespace DenseHC.Factor.Circuit
open Finset
open scoped Classical

variable {X I J A : Type} {S : Env X}

theorem fold_and (ready : Ready S) (s : Finset I) (p : I → Test X)
    (hp : ∀ i ∈ s, Wire S (p i)) :
    ∃ T, Spent S T s.card ∧ Wire T (fun x => ∀ i ∈ s, p i x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S,Spent.same _,ready.1.eq (by simp)⟩
  | @insert i s hi ih =>
    obtain ⟨T,t,all⟩ := ih (fun _ h => hp _ (mem_insert_of_mem h))
    obtain ⟨U,u,w⟩ := conj ((hp i (mem_insert_self _ _)).save t) all
    exact ⟨U,t.join u (by rw [card_insert_of_notMem hi]),w.eq (by simp)⟩

theorem fold_or (ready : Ready S) (s : Finset I) (p : I → Test X)
    (hp : ∀ i ∈ s, Wire S (p i)) :
    ∃ T, Spent S T s.card ∧ Wire T (fun x => ∃ i ∈ s, p i x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S,Spent.same _,ready.2.eq (by simp)⟩
  | @insert i s hi ih =>
    obtain ⟨T,t,some⟩ := ih (fun _ h => hp _ (mem_insert_of_mem h))
    obtain ⟨U,u,w⟩ := disj ((hp i (mem_insert_self _ _)).save t) some
    exact ⟨U,t.join u (by rw [card_insert_of_notMem hi]),w.eq (by simp)⟩

theorem all_of [Fintype I] (ready : Ready S) {p : I → Test X} (hp : ∀ i, Wire S (p i)) :
    ∃ T, Spent S T (Fintype.card I) ∧ Wire T (fun x => ∀ i, p i x) := by
  obtain ⟨T,t,h⟩ := fold_and ready univ p (fun i _ => hp i)
  exact ⟨T,t,h.eq (by simp)⟩

theorem any_of [Fintype I] (ready : Ready S) {p : I → Test X} (hp : ∀ i, Wire S (p i)) :
    ∃ T, Spent S T (Fintype.card I) ∧ Wire T (fun x => ∃ i, p i x) := by
  obtain ⟨T,t,h⟩ := fold_or ready univ p (fun i _ => hp i)
  exact ⟨T,t,h.eq (by simp)⟩

theorem Tagged.table [Fintype I] {f : X → I} (h : Tagged S f) (ready : Ready S) (P : I → Prop) :
    ∃ T, Spent S T (Fintype.card I) ∧ Wire T (fun x => P (f x)) := by
  obtain ⟨T,t,hp⟩ := fold_or ready (univ.filter P) (fun i x => f x = i) (fun i _ => h i)
  refine ⟨T,t.le (card_le_univ _),hp.eq ?_⟩
  intro x
  constructor
  · rintro ⟨i,hi,eq⟩; exact eq.symm ▸ (mem_filter.mp hi).2
  · exact fun he => ⟨_,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

theorem Tagged.map [Fintype I] [Fintype J] {f : X → I} (h : Tagged S f) (ready : Ready S)
    (g : I → J) : ∃ T, Spent S T (Fintype.card J * Fintype.card I) ∧ Tagged T (g ∘ f) :=
  wires (fun j x => g (f x) = j) _ (fun e j => (h.save e).table (ready.save e) (fun i => g i = j))

theorem Tagged.pair [Fintype I] [Fintype J] {f : X → I} {g : X → J}
    (hf : Tagged S f) (hg : Tagged S g) :
    ∃ T, Spent S T (Fintype.card (I × J)) ∧ Tagged T (fun x => (f x,g x)) := by
  obtain ⟨T,t,h⟩ := wires (S := S) (fun ij : I × J => fun x => (f x,g x) = ij) 1
    (by
      intro U n e ij
      obtain ⟨W,w,h⟩ := conj ((hf ij.1).save e) ((hg ij.2).save e)
      exact ⟨W,w,h.eq (fun _ => ⟨fun e => Prod.ext e.1 e.2,
        fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩⟩)⟩)
  exact ⟨T,t.le (by simp),h⟩

theorem tagged_array [Fintype I] [Fintype J] {f : X → I → J} (ready : Ready S)
    (hf : ∀ i, Tagged S (fun x => f x i)) :
    ∃ T, Spent S T (Fintype.card (I → J) * Fintype.card I) ∧ Tagged T f := by
  apply wires (fun y x => f x = y)
  intro T n e y
  obtain ⟨U,u,h⟩ := all_of (ready.save e) (p := fun i x => f x i = y i)
    (fun i => (hf i (y i)).save e)
  exact ⟨U,u,h.eq (fun _ => ⟨funext,fun h i => congrFun h i⟩)⟩

theorem tag_bit {p : Test X} (hp : Wire S p) :
    ∃ T, Spent S T 1 ∧ Tagged T (fun x => decide (p x)) := by
  obtain ⟨T,t,h⟩ := neg hp
  refine ⟨T,t,?_⟩
  rintro (_|_)
  · exact h.eq (by simp)
  · exact (hp.save t).eq (by simp)

noncomputable def tableCost (I : Type) [Fintype I] : ℕ :=
  Fintype.card I + Fintype.card (I → Bool) * Fintype.card I + Fintype.card (I → Bool)

/-- A hardwired constant-arity Boolean function. This bound is used only on
alphabets whose cardinality is independent of order. -/
theorem table [Fintype I] (ready : Ready S) (x : X → I → Bool)
    (hx : ∀ i, Wire S (fun a => x a i = true)) (p : (I → Bool) → Prop) :
    ∃ T, Spent S T (tableCost I) ∧ Wire T (fun a => p (x a)) := by
  obtain ⟨T,t,h⟩ := parallel (S := S) (P := fun T i => Tagged T (fun a => x a i)) 1
    (fun e h => h.save e) (by
      intro U n e i
      obtain ⟨W,w,k⟩ := tag_bit ((hx i).save e)
      exact ⟨W,w,fun b => (k b).eq (by intro a; cases b <;> simp)⟩)
  obtain ⟨U,u,k⟩ := tagged_array (f := x) (ready.save t) h
  obtain ⟨W,w,out⟩ := k.table ((ready.save t).save u) p
  exact ⟨W,((t.thenPay u).thenPay w).le (by simp [tableCost]),out⟩

theorem mux {p q r : Test X} (hp : Wire S p) (hq : Wire S q) (hr : Wire S r) :
    ∃ T, Spent S T 3 ∧ Wire T (fun x => if p x then q x else r x) := by
  obtain ⟨T,t,l⟩ := conj hp hq
  obtain ⟨U,u,r'⟩ := gate (r := fun x => ¬ p x ∧ r x) (hp.save t) (hr.save t)
    (fun a b => !a && b) (by intro x; simp)
  obtain ⟨W,w,out⟩ := disj (l.save u) r'
  refine ⟨W,(t.thenPay u).thenPay w,out.eq ?_⟩
  intro x
  by_cases h : p x <;> simp [h]

end DenseHC.Factor.Circuit
