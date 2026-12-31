module

public import DenseHCApplyPlan

@[expose] public section

namespace DenseHC.Factor.Circuit
open Assign Finset
open scoped Classical

variable {X I V : Type} [Fintype V] {S : Env X} {p : X → Labels V I}
  {G : X → DGraph V} {m : X → Menu V I}

theorem local_menu (ready : Ready S) (G Q : X → V → Prop)
    (g : ∀ i, Wire S (fun x => G x i)) (l : ∀ i, Wire S (fun x => Q x i)) (A : ℝ) :
    ∃ T, Spent S T (25 * Fintype.card V + 14) ∧
      Wire T (fun x => A ≤ size (fun i => Q x i ∧ G x i)) := by
  obtain ⟨T,t,bits⟩ := wires (S := S) (fun i x => Q x i ∧ G x i) 1
    (fun e i => conj ((l i).save e) ((g i).save e))
  obtain ⟨U,u,w⟩ := threshold_size (ready.save t) (fun x i => Q x i ∧ G x i) bits A
  exact ⟨U,t.join u (by omega),w⟩

variable [Fintype I]

theorem menus (ready : Ready S) (g : Matrix S G) (l : Labeled S p) (A : ℝ)
    (hn : 1 ≤ Fintype.card V) :
    ∃ T, Spent S T (78 * Fintype.card I * Fintype.card V ^ 2) ∧
      Menus T (fun x => eligible (G x) (p x) A) := by
  let r := fun z : V × I => fun x => A ≤ outTo (G x) z.1 ((p x).Y z.2)
  let c := fun z : V × I => fun x => A ≤ inFrom (G x) z.1 ((p x).X z.2)
  obtain ⟨T,t,row⟩ := wires (S := S) r (25 * Fintype.card V + 14) (fun e z =>
    local_menu (ready.save e) (fun x => G x z.1) (fun x => (p x).Y z.2)
      (fun i => (g z.1 i).save e) (fun i => (l.2 i z.2).save e) A)
  obtain ⟨U,u,col⟩ := wires (S := T) c (25 * Fintype.card V + 14) (fun e z =>
    local_menu (ready.save (t.thenPay e)) (fun x i => G x i z.1) (fun x => (p x).X z.2)
      (fun i => (g i z.1).save (t.thenPay e)) (fun i => (l.1 i z.2).save (t.thenPay e)) A)
  rw [Fintype.card_prod] at t u
  refine ⟨U,t.join u ?_,fun i a => (row (i,a)).save u,fun i a => col (i,a)⟩
  linarith only [Nat.mul_le_mul_left (Fintype.card V * Fintype.card I) hn]

noncomputable def settle (i : I) (F : I → Bool) : I :=
  if F i then i else if h : ∃ a, F a = true then Classical.choose h else i

omit [Fintype V] in
theorem settle_ok (p : V → I) (M : V → I → Prop) :
    Starts M p (fun i => settle (p i) (fun a => decide (M i a))) := by
  intro i
  constructor
  · intro hi; simp [settle,hi]
  · rintro ⟨a,ha⟩
    change M i (settle (p i) (fun j => decide (M i j)))
    have ex : ∃ j, decide (M i j) = true := ⟨a,decide_eq_true ha⟩
    rw [settle,dite_eq_left ex]
    split
    · rename_i h; exact of_decide_eq_true h
    · exact of_decide_eq_true (Classical.choose_spec ex)

noncomputable def startCost (I : Type) [Fintype I] :=
  Fintype.card I + Fintype.card (I → Bool) * Fintype.card I +
    Fintype.card (I × (I → Bool)) + Fintype.card I * Fintype.card (I × (I → Bool))

omit [Fintype V] in
theorem settle_gate {i : X → I} (ready : Ready S) (l : Tagged S i) (M : X → I → Prop)
    (h : ∀ j, Wire S (fun x => M x j)) :
    ∃ T, Spent S T (startCost I) ∧ Tagged T (fun x => settle (i x) (fun j => decide (M x j))) := by
  obtain ⟨T,t,tags⟩ := parallel (S := S) (P := fun T j => Tagged T (fun x => decide (M x j))) 1
    (fun e a => a.save e) (fun e j => tag_bit ((h j).save e))
  obtain ⟨U,u,f⟩ := tagged_array (f := fun x j => decide (M x j)) (ready.save t) tags
  obtain ⟨D,d,joint⟩ := (l.save (t.thenPay u)).pair f
  obtain ⟨W,w,out⟩ := joint.map (ready.save ((t.thenPay u).thenPay d)) (fun z => settle z.1 z.2)
  exact ⟨W,((t.thenPay u).thenPay d).join w (by unfold startCost; rw [mul_one]),out⟩

theorem «initialize» (ready : Ready S) (l : Labeled S p) (menu : Menus S m) :
    ∃ T, ∃ r : X → Labels V I, Spent S T (2 * startCost I * Fintype.card V) ∧ Labeled T r ∧
      ∀ x, Assign.Initial (m x) (p x) (r x) := by
  let row := fun x i => settle ((p x).row i) (fun a => decide ((m x).row i a))
  let col := fun x i => settle ((p x).col i) (fun a => decide ((m x).col i a))
  obtain ⟨T,t,rows⟩ := parallel (S := S) (P := fun T i => Tagged T (fun x => row x i)) (startCost I)
    (fun e h => h.save e) (fun e i => settle_gate (ready.save e) ((l.1 i).save e)
      (fun x => (m x).row i) (fun a => (menu.1 i a).save e))
  obtain ⟨U,u,cols⟩ := parallel (S := T) (P := fun T i => Tagged T (fun x => col x i)) (startCost I)
    (fun e h => h.save e) (fun e i => settle_gate (ready.save (t.thenPay e)) ((l.2 i).save (t.thenPay e))
      (fun x => (m x).col i) (fun a => (menu.2 i a).save (t.thenPay e)))
  exact ⟨U,fun x => ⟨row x,col x⟩,t.join u (le_of_eq (by ring)),⟨fun i => (rows i).save u,cols⟩,
    fun _ => ⟨settle_ok _ _,settle_ok _ _⟩⟩

end DenseHC.Factor.Circuit
