module

public import DenseHCConstrained
public import DenseHCVirtualGates

@[expose] public section

namespace DenseHC.Factor.Circuit
open Finset Assign Profile
open scoped Classical

variable {X I V : Type} {S T : Env X} {c : ℕ} {m : X → Menu V I} {p : X → Labels V I}

def Menus (S : Env X) (m : X → Menu V I) :=
  (∀ i a, Wire S (fun x => (m x).row i a)) ∧ (∀ i a, Wire S (fun x => (m x).col i a))

theorem Menus.save (h : Menus S m) (e : Spent S T c) : Menus T m :=
  ⟨fun i a => (h.1 i a).save e,fun i a => (h.2 i a).save e⟩

/-- The controller sees only signs of label excesses and availability of each
ordered label transfer, not any vertex index. -/
abbrev Bus (I : Type) := (Bool × I) ⊕ (Bool × I × I)

noncomputable def control (m : Menu V I) (p : Labels V I) : Bus I → Bool
  | .inl (false,i) => decide (0 < net p i)
  | .inl (true,i) => decide (net p i < 0)
  | .inr (false,a,b) => decide (available m.row p.row a b)
  | .inr (true,a,b) => decide (available m.col p.col a b)

variable [Fintype I]

def works (z : Bus I → Bool) (f : Plan I) :=
  ∃ a b, z (.inl (false,a)) = true ∧ z (.inl (true,b)) = true ∧
    (∀ i, f.1 i = i ∨ z (.inr (false,i,f.1 i)) = true) ∧
    (∀ i, f.2 i = i ∨ z (.inr (true,i,f.2 i)) = true) ∧
    (∀ s, shift f.1 s - shift f.2 s = ind (b ∈ s) - ind (a ∈ s))

noncomputable def plan (z : Bus I → Bool) : Plan I :=
  if ok : ∃ f, works z f then Classical.choose ok else (id,id)

theorem works_iff (m : Menu V I) (p : Labels V I) (f : Plan I) :
    works (control m p) f ↔ Augment m p f := by
  unfold works Augment
  simp only [control,decide_eq_true_eq]
  refine exists_congr fun a => exists_congr fun b => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.row,h.col,h.change⟩⟩

theorem plan_spec (m : Menu V I) (p : Labels V I) :
    Augment m p (plan (control m p)) ∨
      (plan (control m p) = (id,id) ∧ ¬ ∃ f, Augment m p f) := by
  unfold plan
  split
  · rename_i h; exact Or.inl ((works_iff _ _ _).mp (Classical.choose_spec h))
  · rename_i h
    exact Or.inr ⟨rfl,fun ⟨f,hf⟩ => h ⟨f,(works_iff _ _ _).mpr hf⟩⟩

variable [Fintype V]

omit [Fintype I] in
theorem active_move (ready : Ready S) (f : X → V → I) (M : X → V → I → Prop)
    (h : ∀ i, Tagged S (fun x => f x i)) (g : ∀ i a, Wire S (fun x => M x i a)) (a b : I) :
    ∃ T, Spent S T (2 * Fintype.card V) ∧ Wire T (fun x => available (M x) (f x) a b) := by
  obtain ⟨T,k,w⟩ := wires (S := S) (fun i x => f x i = a ∧ M x i b) 1
    (fun e i => conj ((h i a).save e) ((g i b).save e))
  obtain ⟨U,u,h'⟩ := any_of (ready.save k) w
  exact ⟨U,k.join u (by omega),h'⟩

omit [Fintype I] in
theorem more (ready : Ready S) (P Q : X → V → Prop)
    (a : ∀ i, Wire S (fun x => P x i)) (b : ∀ i, Wire S (fun x => Q x i)) (k : ℕ) :
    ∃ T, Spent S T (49 * Fintype.card V + 15) ∧
      Wire T (fun x => size (P x) - size (Q x) > (k : ℝ)) := by
  let F : X → V ⊕ V → Prop := fun x => Sum.elim (Q x) (fun i => ¬ P x i)
  obtain ⟨T,t,w⟩ := wires (S := S) (fun i x => ¬ P x i) 1 (fun e i => neg ((a i).save e))
  have avail : ∀ i, Wire T (fun x => F x i) := by
    rintro (i|i)
    · exact (b i).save t
    · exact w i
  obtain ⟨U,u,le⟩ := threshold_size (ready.save t) F avail ((Nat.card V : ℝ) - k)
  obtain ⟨D,d,h⟩ := neg le
  rw [Fintype.card_sum] at u
  refine ⟨D,(t.thenPay u).join d (by omega),h.eq ?_⟩
  intro x
  have eq : size (F x) = size (Q x) + size (fun i => ¬ P x i) := by
    rw [size_sum,Fintype.sum_sum_type,size_sum,size_sum]
    rfl
  have part := size_partition (fun _ : V => True) (P x)
  simp only [true_and,size_all] at part
  rw [not_le]; constructor <;> intro <;> linarith

omit [Fintype I] in
theorem bus_bit (ready : Ready S) (l : Labeled S p) (menu : Menus S m) (i : Bus I) :
    ∃ T, Spent S T (49 * Fintype.card V + 15) ∧ Wire T (fun x => control (m x) (p x) i = true) := by
  rcases i with ⟨_|_,a⟩|⟨_|_,a,b⟩
  · obtain ⟨T,t,h⟩ := more ready (fun x => (p x).X a) (fun x => (p x).Y a)
      (fun i => l.1 i a) (fun i => l.2 i a) 0
    exact ⟨T,t,h.eq (by intro x; simp [control,net])⟩
  · obtain ⟨T,t,h⟩ := more ready (fun x => (p x).Y a) (fun x => (p x).X a)
      (fun i => l.2 i a) (fun i => l.1 i a) 0
    exact ⟨T,t,h.eq (by intro x; simp [control,net])⟩
  · obtain ⟨T,t,h⟩ := active_move ready _ _ l.1 menu.1 a b
    exact ⟨T,t.le (by omega),h.eq (by intro x; simp [control])⟩
  · obtain ⟨T,t,h⟩ := active_move ready _ _ l.2 menu.2 a b
    exact ⟨T,t.le (by omega),h.eq (by intro x; simp [control])⟩

noncomputable def controllerCost (I : Type) [Fintype I] :=
  Fintype.card (Bus I) * 64 + Fintype.card (Plan I) * tableCost (Bus I)

theorem controller (ready : Ready S) (l : Labeled S p) (menu : Menus S m)
    (hn : 1 ≤ Fintype.card V) :
    ∃ T, Spent S T (controllerCost I * Fintype.card V) ∧
      Tagged T (fun x => plan (control (m x) (p x))) := by
  let z := fun x => control (m x) (p x)
  obtain ⟨T,t,bits⟩ := wires (S := S) (fun i x => z x i = true) (49 * Fintype.card V + 15)
    (fun e i => bus_bit (ready.save e) (l.save e) (menu.save e) i)
  obtain ⟨U,u,out⟩ := wires (S := T) (fun f x => plan (z x) = f) (tableCost (Bus I))
    (fun e f => table (ready.save (t.thenPay e)) z (fun i => (bits i).save e) (fun v => plan v = f))
  refine ⟨U,t.join u ?_,out⟩
  unfold controllerCost
  linarith only [Nat.mul_le_mul_left (Fintype.card (Bus I)) hn,
    Nat.mul_le_mul_left (Fintype.card (Plan I) * tableCost (Bus I)) hn]

end DenseHC.Factor.Circuit
