module

public import DenseHCResidualGates

@[expose] public section

namespace DenseHC.Factor.Circuit
open Assign Profile Finset
open scoped Classical

variable {X I V : Type} [Fintype I] {S : Env X} {f : X → V → I}
  {M : X → V → I → Prop} {g : X → I → I}

/-- Evaluate a finite-valued multiplexer under a one-hot selector. -/
theorem lookup {i : X → I} (ready : Ready S) (h : Tagged S i) (P : X → I → Prop)
    (wire : ∀ j, Wire S (fun x => P x j)) :
    ∃ T, Spent S T (2 * Fintype.card I) ∧ Wire T (fun x => P x (i x)) := by
  obtain ⟨T,t,bits⟩ := wires (S := S) (fun j x => i x = j ∧ P x j) 1
    (fun e j => conj ((h j).save e) ((wire j).save e))
  obtain ⟨U,u,out⟩ := any_of (ready.save t) bits
  exact ⟨U,t.join u (by omega),out.eq (by simp)⟩

theorem update_bit (ready : Ready S) (tags : ∀ i, Tagged S (fun x => f x i))
    (action : ∀ a, Tagged S (fun x => g x a)) {o : X → I → Option V}
    (pick : ∀ a, Tagged S (fun x => o x a)) (i : V) (j : I) :
    ∃ T, Spent S T (5 * Fintype.card I) ∧
      Wire T (fun x => (if o x (f x i) = some i then g x (f x i) else f x i) = j) := by
  let P := fun x a => (if o x a = some i then g x a else a) = j
  obtain ⟨T,t,bits⟩ := wires (S := S) (fun a x => P x a) 3 (by
    intro W n e a
    obtain ⟨U,u,w⟩ := mux ((pick a (some i)).save e) ((action a j).save e) ((ready.const (a = j)).save e)
    refine ⟨U,u,w.eq ?_⟩
    intro x; by_cases b : o x a = some i <;> simp [P,b])
  obtain ⟨U,u,h⟩ := lookup (ready.save t) ((tags i).save t) P bits
  exact ⟨U,t.join u (by omega),h⟩

variable [Fintype V]

theorem pick_label (ready : Ready S) (tags : ∀ i, Tagged S (fun x => f x i))
    (menu : ∀ i a, Wire S (fun x => M x i a)) (action : ∀ a, Tagged S (fun x => g x a)) (a : I) :
    ∃ T, Spent S T (Fintype.card V * (2 * Fintype.card I + 3)) ∧
      ∃ o, Tagged T o ∧ ∀ x, First (fun i => f x i = a ∧ M x i (g x a)) (o x) := by
  let P := fun x i => f x i = a ∧ M x i (g x a)
  obtain ⟨T,t,w⟩ := wires (S := S) (fun i x => P x i) (2 * Fintype.card I + 1) (by
    intro U n e i
    obtain ⟨W,h,q⟩ := lookup (ready.save e) ((action a).save e) (fun x => M x i)
      (fun j => (menu i j).save e)
    obtain ⟨Y,y,out⟩ := conj ((tags i a).save (e.thenPay h)) q
    exact ⟨Y,h.thenPay y,out⟩)
  obtain ⟨U,o,u,tag,ok⟩ := first_in (ready.save t) P univ (fun i _ => w i)
  rw [card_univ] at u
  exact ⟨U,t.join u (le_of_eq (by ring)),o,tag,fun x => by simpa only [P,mem_univ,true_and] using ok x⟩

noncomputable def shoreCost (I : Type) [Fintype I] :=
  Fintype.card I * (2 * Fintype.card I + 3) + Fintype.card I * (5 * Fintype.card I)

theorem apply_shore (ready : Ready S) (tags : ∀ i, Tagged S (fun x => f x i))
    (menu : ∀ i a, Wire S (fun x => M x i a)) (action : ∀ a, Tagged S (fun x => g x a)) :
    ∃ T, ∃ r : X → V → I, Spent S T (shoreCost I * Fintype.card V) ∧
      (∀ i, Tagged T (fun x => r x i)) ∧ ∀ x, ∃ o, Realizes (M x) (f x) (r x) (g x) o := by
  let P := fun (T : Env X) a => ∃ o, Tagged T o ∧ ∀ x, First (fun i => f x i = a ∧ M x i (g x a)) (o x)
  obtain ⟨T,t,all⟩ := parallel (S := S) (P := P) (Fintype.card V * (2 * Fintype.card I + 3))
    (fun e ⟨o,h,k⟩ => ⟨o,h.save e,k⟩) (fun e a => pick_label (ready.save e)
      (fun i => (tags i).save e) (fun i j => (menu i j).save e) (fun j => (action j).save e) a)
  unfold P at all
  choose o pick good using all
  let r := fun x i => if o (f x i) x = some i then g x (f x i) else f x i
  obtain ⟨U,u,out⟩ := wires (S := T) (fun z : V × I => fun x => r x z.1 = z.2)
    (5 * Fintype.card I) (fun e z => update_bit (o := fun x a => o a x) (ready.save (t.thenPay e))
      (fun i => (tags i).save (t.thenPay e)) (fun a => (action a).save (t.thenPay e))
      (fun a => (pick a).save e) z.1 z.2)
  rw [Fintype.card_prod] at u
  exact ⟨U,r,t.join u (le_of_eq (by unfold shoreCost; ring)),fun i a => out (i,a),
    fun x => ⟨fun a => o a x,fun _ => rfl,fun a => good a x⟩⟩

variable {m : X → Menu V I} {p : X → Labels V I}

noncomputable def moveCost (I : Type) [Fintype I] := controllerCost I +
  2 * Fintype.card I * Fintype.card I * Fintype.card (Plan I) + 2 * shoreCost I

theorem move_one (ready : Ready S) (l : Labeled S p) (menu : Menus S m) (hn : 1 ≤ Fintype.card V) :
    ∃ T, ∃ r : X → Labels V I, Spent S T (moveCost I * Fintype.card V) ∧ Labeled T r ∧
      ∀ x, LegalAssignment (m x) (p x) → Iteration (m x) (p x) (r x) := by
  let a := fun x => plan (control (m x) (p x))
  obtain ⟨T,t,tag⟩ := controller ready l menu hn
  let P := fun (z : Bool × I × I) x => (if z.1 then (a x).2 else (a x).1) z.2.1 = z.2.2
  obtain ⟨U,u,h⟩ := wires (S := T) P (Fintype.card (Plan I)) (fun e z =>
    (tag.save e).table (ready.save (t.thenPay e)) (fun f => (if z.1 then f.2 else f.1) z.2.1 = z.2.2))
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_prod] at u
  have k := t.thenPay u
  obtain ⟨A,v,row,rt,realR⟩ := apply_shore (g := fun x => (a x).1) (ready.save k)
    (l.save k).1 (menu.save k).1 (fun i j => h (false,i,j))
  obtain ⟨D,w,col,ct,realC⟩ := apply_shore (g := fun x => (a x).2) (ready.save (k.thenPay row))
    (l.save (k.thenPay row)).2 (menu.save (k.thenPay row)).2 (fun i j => (h (true,i,j)).save row)
  refine ⟨D,fun x => ⟨v x,w x⟩,((t.thenPay u).thenPay row).join col ?_,
    ⟨fun i => (rt i).save col,ct⟩,?_⟩
  · unfold moveCost
    linarith only [Nat.mul_le_mul_left (2 * Fintype.card I * Fintype.card I * Fintype.card (Plan I)) hn]
  · intro x legal
    obtain ⟨o,hr⟩ := realR x
    obtain ⟨b,hc⟩ := realC x
    rcases plan_spec (m x) (p x) with yes|⟨eq,no⟩
    · exact step legal yes hr hc
    · have idle : a x = (id,id) := eq
      have vr : v x = (p x).row := by funext i; rw [hr.1,idle]; simp
      have wc : w x = (p x).col := by funext i; rw [hc.1,idle]; simp
      change Iteration (m x) (p x) ⟨v x,w x⟩
      rw [vr,wc]
      exact stopped legal no

end DenseHC.Factor.Circuit
