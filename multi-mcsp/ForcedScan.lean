module

public import ForcedStore

@[expose] public section
namespace Multi.Hard.Path
open Multi.TM Multi.BudgetPins Multi.QueryTail

variable {X : Type} {m n : X → ℕ} {Γ : X → Store} {s : ∀ z, State (n z)}
    {q : ∀ z, Option (Query (n z))} {t r : X → ℕ}

private theorem pick_decided {α : Type} (p : Prop) [Decidable p] (a b : α) :
    (if decide p then a else b) = if p then a else b := by
  by_cases h : p <;> simp [h]

private theorem same_branches {α : Type} {p : Prop} {d e : Decidable p}
    {a b c u : α} (left : a = b) (right : c = u) : @ite α p d a c = @ite α p e b u := by
  cases Subsingleton.elim d e
  rw [left,right]

private theorem same_decision {p : Prop} {d e : Decidable p} : @decide p d = @decide p e :=
  congrArg (@decide p) (Subsingleton.elim d e)

theorem chooseToken (hn : U m Γ n) (st : Stored m Γ s) (ht : U m Γ t) (hr : U m Γ r) :
    U m Γ (fun z => selectStep (s z).1 (t z) (r z)) := by
  have idx : U m Γ (fun z => coord (t z)) := (ht.op (U.const 2) .div).op (U.const 1) .sub
  have mark := st.mark hn idx
  have read := st.symbol hn idx
  have same := Bit.eq read.word (ht.op (U.const 2) .mod)
  refine ((Bit.lt ht (U.const 2)).number ht (mark.number (same.number (U.const 1) hr) ht)).congr ?_
  intro z
  rw [pick_decided,pick_decided]
  simp only [selectStep,Exec.Op.apply]
  exact same_branches rfl (same_branches (same_branches rfl rfl) rfl)

/-- The loop length is the *physical bit length* of the literal listing. It
    dominates the token count, and absent tokens behave like a terminal 0. -/
theorem scan (hn : U m Γ n) (st : Stored m Γ s)
    (response : C m Γ (fun z => pack (packet (q z)))) :
    U m Γ (fun z => select (s z).1 (packet (q z))) := by
  let v := fun z i => unary (select (s z).1 ((packet (q z)).drop i))
  have length (l : List ℕ) : l.length ≤ (pack l).length := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih => simp [pack]; omega
  have init : C m Γ (fun z => v z (pack (packet (q z))).length) := by
    refine C.nil.congr ?_
    intro z; unfold v
    rw [List.drop_eq_nil_of_le (length _),select]; rfl
  have k := ((U.const 2).op hn .mul).op (U.const 1) .add
  have bound (z : X) (i : ℕ) (_hi : i ≤ (pack (packet (q z))).length) :
      (v z i).length ≤ 2*n z+1 := by
    unfold v
    rw [unary_length]
    refine select_bound _ _ ?_
    intro t ht
    have mem := List.mem_append_right ((packet (q z)).take i) ht
    rw [List.take_append_drop] at mem
    exact packet_bound _ _ mem
  refine (C_range response.length v _ k.bound bound init ?_).congr fun z => by simp [v]
  intro Y d Δ f i _ lift idx rest
  have suffix : U d Δ (fun y => select (s (f y)).1 ((packet (q (f y))).drop (i y+1))) := rest
  have token := C.unpack (l := fun y => packet (q (f y))) (lift response) idx
  exact (chooseToken (lift.word hn) (st.lift lift) token suffix).bits.congr
    fun _ => congrArg unary (select_drop ..)

private theorem nonempty {b : ℕ} (u : Query b) : (pack (tokens u)).head? ≠ none := by
  cases u <;> simp [tokens,pack]

private theorem nextHistory (st : Stored m Γ s) (hn : U m Γ n)
    (response : C m Γ (fun z => pack (packet (q z))))
    (selected : U m Γ (fun z => select (s z).1 (packet (q z)))) :
    C m Γ (fun z => (advance (s z) (q z)).2) := by
  have hist := st.history hn
  have code := selected.min (U.const 1)
  have cons := code.bits.cond none (hist.cons false) (hist.cons true)
  refine (response.cond none hist cons).congr ?_
  intro z
  cases q z with
  | none => rfl
  | some a =>
    rw [packet,ite_eq_right (nonempty a),min_comm,← (select_force (s z).1 a).1,advance]
    cases (forceQuery (s z).1 a).2 <;> rfl

theorem advanceStore (hn : U m Γ n) (st : Stored m Γ s)
    (response : C m Γ (fun z => pack (packet (q z)))) :
    Stored m Γ (n := n) (fun z => advance (s z) (q z)) := by
  have selected := scan hn st response
  refine writeStore hn _ (nextHistory st hn response selected) ?_
  intro Y d Δ f i hi lift idx
  have code := lift.word selected
  have hit := Bit.eq (code.op (U.const 2) .div) (idx.op (U.const 1) .add)
  have pol := Bit.eq (code.op (U.const 2) .mod) (U.const 1)
  have old := st.lift lift
  constructor
  · refine (hit.pick (Bit.const true) (old.mark (lift.word hn) idx)).congr ?_
    intro y
    cases q (f y) with
    | none => simp [packet,select,advance,Exec.Op.apply]
    | some a =>
      rw [pick_decided]
      simp only [packet,advance,Exec.Op.apply]
      refine Eq.trans ?_ ((select_force (s (f y)).1 a).2 ⟨i y,hi y⟩).1.symm
      unfold newFixed
      exact same_branches rfl rfl
  · refine (hit.pick pol (old.symbol (lift.word hn) idx)).congr ?_
    intro y
    cases q (f y) with
    | none => simp [packet,select,advance,Exec.Op.apply]
    | some a =>
      rw [pick_decided]
      simp only [packet,advance,Exec.Op.apply]
      refine Eq.trans ?_ ((select_force (s (f y)).1 a).2 ⟨i y,hi y⟩).2.symm
      unfold newValue
      exact same_branches same_decision rfl

end Multi.Hard.Path
