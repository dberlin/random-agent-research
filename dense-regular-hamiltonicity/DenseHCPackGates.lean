module

public import DenseHCEligibilityGates
public import DenseHCPacking

@[expose] public section

namespace DenseHC.Factor.Circuit
open Finset Profile
open scoped Classical

variable {X V A : Type} {S T : Env X}

theorem first_in (ready : Ready S) (P : X → A → Prop) (s : Finset A)
    (w : ∀ i ∈ s, Wire S (fun x => P x i)) :
    ∃ T o, Spent S T (2 * s.card) ∧ Tagged T o ∧ ∀ x, First (fun i => i ∈ s ∧ P x i) (o x) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨S,fun _ => none,by simpa using Spent.same S,fun _ => ready.const _,?_⟩
    intro _; simp [First]
  | @insert i s hi ih =>
    obtain ⟨T,o,t,h,good⟩ := ih (fun j hj => w j (mem_insert_of_mem hj))
    let take := fun x => o x = none ∧ P x i
    let a := fun x => if take x then some i else o x
    have free : ∀ x, o x ≠ some i := fun x e => hi ((good x).1 i e).1
    have p := (w i (mem_insert_self _ _)).save t
    obtain ⟨U,u,k⟩ := conj (h none) p
    obtain ⟨W,b,empty⟩ := gate (r := fun x => o x = none ∧ ¬ P x i) ((h none).save u)
      (p.save u) (fun v w => v && !w) (by intro x; simp)
    refine ⟨W,a,(t.thenPay u).join b (by rw [card_insert_of_notMem hi]; omega),?_,?_⟩
    · rintro (_|j)
      · apply empty.eq
        intro x
        by_cases e : o x = none <;> by_cases q : P x i <;> simp [a,take,e,q]
      by_cases ji : j = i
      · subst j
        apply (k.save b).eq
        intro x
        by_cases e : take x
        · rw [show a x = some i from ite_eq_left e]; exact iff_of_true e rfl
        · rw [show a x = o x from ite_eq_right e]; exact iff_of_false e (free x)
      apply ((h (some j)).save (u.thenPay b)).eq
      intro x
      by_cases e : take x
      · rw [show a x = some i from ite_eq_left e,e.1]; simp [Ne.symm ji]
      · rw [show a x = o x from ite_eq_right e]
    · intro x
      constructor
      · intro j eq
        by_cases e : take x
        · rw [show a x = some i from ite_eq_left e] at eq
          rw [← Option.some.inj eq]; exact ⟨mem_insert_self _ _,e.2⟩
        rw [show a x = o x from ite_eq_right e] at eq
        obtain ⟨m,q⟩ := (good x).1 _ eq
        exact ⟨mem_insert_of_mem m,q⟩
      · rintro j ⟨hj,q⟩
        by_cases e : take x
        · exact ⟨i,ite_eq_left e⟩
        rw [show a x = o x from ite_eq_right e]
        rcases mem_insert.mp hj with eq|old
        · subst j
          cases h' : o x with
          | none => exact (e ⟨h',q⟩).elim
          | some y => exact ⟨y,rfl⟩
        · exact (good x).2 _ ⟨old,q⟩

variable [Fintype V] {r : ℕ}

theorem ends_of_pick {o : X → Option (V × V)} (ready : Ready S) (h : Tagged S o) (v : V) (b : Bool) :
    ∃ T, Spent S T (Fintype.card V) ∧
      Wire T (fun x => ∃ e, o x = some e ∧ (if b then e.1 else e.2) = v) := by
  cases b
  · obtain ⟨T,t,k⟩ := any_of ready (p := fun i x => o x = some (i,v)) (fun i => h _)
    exact ⟨T,t,k.eq (by intro x; simp)⟩
  · obtain ⟨T,t,k⟩ := any_of ready (p := fun j x => o x = some (v,j)) (fun j => h _)
    exact ⟨T,t,k.eq (by intro x; simp)⟩

theorem touched {o : X → Option (V × V)} (ready : Ready S) (h : Tagged S o) (v : V) :
    ∃ T, Spent S T (2 * Fintype.card V + 1) ∧
      Wire T (fun x => ∃ e, o x = some e ∧ touches e v) := by
  obtain ⟨T,t,a⟩ := ends_of_pick ready h v true
  obtain ⟨U,u,b⟩ := ends_of_pick (ready.save t) (h.save t) v false
  obtain ⟨W,w,k⟩ := disj (a.save u) b
  refine ⟨W,(t.thenPay u).join w (by omega),k.eq ?_⟩
  intro x
  simp only [ite_true,Bool.false_eq_true,ite_false,touches,and_or_left,exists_or]

theorem used_wire {s : X → Fin r → Option (V × V)} (ready : Ready S)
    (h : ∀ a, Tagged S (fun x => s x a)) (v : V) :
    ∃ T, Spent S T (r * (2 * Fintype.card V + 2)) ∧ Wire T (fun x => used (s x) v) := by
  obtain ⟨T,t,ws⟩ := wires (S := S) (fun a x => ∃ e, s x a = some e ∧ touches e v)
    (2 * Fintype.card V + 1) (fun e a => touched (ready.save e) ((h a).save e) v)
  obtain ⟨U,u,out⟩ := any_of (ready.save t) ws
  rw [Fintype.card_fin] at t u
  exact ⟨U,t.join u (le_of_eq (by ring)),out⟩

def packingCost : ℕ → ℕ
  | 0 => 0
  | r+1 => packingCost r + 4*r + 4

theorem pack_gates (ready : Ready S) (E : X → V × V → Prop) (h : ∀ i, Wire S (fun x => E x i))
    (hn : 1 ≤ Fintype.card V) (r : ℕ) :
    ∃ T, ∃ s : X → Fin r → Option (V × V), Spent S T (packingCost r * Fintype.card V ^ 2) ∧
      (∀ a, Tagged T (fun x => s x a)) ∧ ∀ x, Packing (E x) (s x) := by
  induction r with
  | zero => exact ⟨S,fun _ _ => none,(Spent.same _).le (Nat.zero_le _),fun a => Fin.elim0 a,
      fun _ => packing_zero _⟩
  | succ r ih =>
    obtain ⟨T,s,t,tags,pack⟩ := ih
    obtain ⟨U,u,touch⟩ := wires (S := T) (fun v x => used (s x) v) (r * (2 * Fintype.card V + 2))
      (fun e v => used_wire ((ready.save t).save e) (fun i => (tags i).save e) v)
    let P := fun x => remaining (E x) (s x)
    obtain ⟨W,w,can⟩ := wires (S := U) (fun e x => P x e) 2 (by
      intro D n k e
      obtain ⟨Y,y,free⟩ := gate (r := fun x => ¬ used (s x) e.1 ∧ ¬ used (s x) e.2)
        ((touch e.1).save k) ((touch e.2).save k) (fun a b => !a && !b) (by intro x; simp)
      obtain ⟨Z,z,valid⟩ := conj ((h e).save (((t.thenPay u).thenPay k).thenPay y)) free
      exact ⟨Z,y.thenPay z,valid⟩)
    obtain ⟨B,o,b,tag,chosen⟩ := first_in (ready.save ((t.thenPay u).thenPay w)) P univ
      (fun i _ => can i)
    refine ⟨B,fun x => Fin.cons (o x) (s x),((t.thenPay u).thenPay w).join b ?_,?_,?_⟩
    · rw [card_univ,Fintype.card_prod,packingCost]
      linarith only [Nat.mul_le_mul_left (r * Fintype.card V) hn]
    · intro a
      induction a using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using tag
      | succ a => simpa only [Fin.cons_succ] using (tags a).save ((u.thenPay w).thenPay b)
    · intro x
      apply (pack x).step
      simpa only [P,mem_univ,true_and] using chosen x

end DenseHC.Factor.Circuit
