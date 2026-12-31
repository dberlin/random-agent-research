module

public import DenseHCSlotGates
public import DenseHCSignature

@[expose] public section

namespace DenseHC.Factor.Circuit
open Finset Profile
open scoped Classical

variable {X V I B : Type} [Fintype V] {S : Env X} {p : X → Labels V I}
  {G : X → DGraph V} {Z : X → B → V → Prop} {b : ℕ}

theorem probe_wire (ready : Ready S) (labels : Labeled S p) (a : I) (j : Fin (2*b+1)) :
    ∃ T, Spent S T (49 * Fintype.card V + 14) ∧ Wire T (fun x => Probe (p x) a j) := by
  let P : X → V ⊕ V → Prop := fun x => Sum.elim ((p x).X a) (fun i => ¬ (p x).Y a i)
  obtain ⟨T,t,c⟩ := wires (S := S) (fun i x => ¬ (p x).Y a i) 1
    (fun e i => neg ((labels.2 i a).save e))
  have avail : ∀ i, Wire T (fun x => P x i) := by
    rintro (i|i)
    · exact (labels.1 i a).save t
    · exact c i
  obtain ⟨U,u,out⟩ := threshold_size (ready.save t) P avail
    ((Nat.card V : ℝ) + j.val - b)
  rw [Fintype.card_sum] at u
  refine ⟨U,t.join u (by omega),out.eq ?_⟩
  intro x
  have eq : size (P x) = size ((p x).X a) + size (fun i => ¬ (p x).Y a i) := by
    rw [size_sum,Fintype.sum_sum_type,size_sum,size_sum]
    rfl
  have part := size_partition (fun _ : V => True) ((p x).Y a)
  simp only [true_and,size_all] at part
  have signed : size (P x) + size ((p x).Y a) = size ((p x).X a) + Nat.card V := by linarith
  have bound : Probe (p x) a j ↔
      (j.val : ℝ) + size ((p x).Y a) ≤ b + size ((p x).X a) := by
    rw [size_filter,size_filter]
    unfold Probe rows cols
    exact_mod_cast Iff.rfl
  rw [bound]; constructor <;> intro <;> linarith

variable [Fintype B]

omit [Fintype V] in
theorem ordinary (ready : Ready S) (names : Named S Z) (i : V) :
    ∃ T, Spent S T (Fintype.card B + 1) ∧ Wire T (fun x => ¬ Special (Z x) i) := by
  obtain ⟨T,t,h⟩ := any_of ready (p := fun a x => Z x a i) (fun a => names a i)
  obtain ⟨U,u,w⟩ := neg h
  exact ⟨U,t.thenPay u,w⟩

theorem type_wire (ready : Ready S) (labels : Labeled S p) (g : Matrix S G) (names : Named S Z)
    (t : I × I) : ∃ U, Spent S U ((2 * Fintype.card B + 7) * Fintype.card V ^ 2) ∧
      Wire U (fun x => openType (G x) (p x) (Z x) t) := by
  let P := fun (e : V × V) x => G x e.1 e.2 ∧ ¬ Special (Z x) e.1 ∧ ¬ Special (Z x) e.2 ∧
    (p x).row e.1 = t.1 ∧ (p x).col e.2 = t.2
  obtain ⟨T,k,h⟩ := wires (S := S) P (2 * Fintype.card B + 6) (by
    intro F n e z
    obtain ⟨D,a,x⟩ := ordinary (ready.save e) (names.save e) z.1
    obtain ⟨E,b,y⟩ := ordinary (ready.save (e.thenPay a)) (names.save (e.thenPay a)) z.2
    have l := labels.save ((e.thenPay a).thenPay b)
    obtain ⟨H,c,same⟩ := conj (l.1 z.1 t.1) (l.2 z.2 t.2)
    obtain ⟨J,d,r⟩ := conj (y.save c) same
    obtain ⟨K,f,q⟩ := conj (x.save ((b.thenPay c).thenPay d)) r
    obtain ⟨U,u,w⟩ := conj ((g z.1 z.2).save (((((e.thenPay a).thenPay b).thenPay c).thenPay d).thenPay f)) q
    exact ⟨U,((((a.thenPay b).thenPay c).thenPay d).thenPay f).join u (by omega),w⟩)
  obtain ⟨U,u,w⟩ := any_of (ready.save k) h
  rw [Fintype.card_prod] at k u
  exact ⟨U,k.join u (le_of_eq (by ring)),w.eq (by intro x; simp [P,openType])⟩

end DenseHC.Factor.Circuit
