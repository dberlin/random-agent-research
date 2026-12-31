module

public import DenseHCSeedPool
public import DenseHCHalveGates
public import DenseHCSlotGates

@[expose] public section

namespace DenseHC.Factor.Circuit
open Pool Sample Finset
open scoped Classical

variable {X V I J : Type} [Fintype V] {S : Env X} {B : X → DGraph V}

theorem close_gate (ready : Ready S) (P Q : X → V → Prop) (p : ∀ i, Wire S (fun x => P x i))
    (q : ∀ i, Wire S (fun x => Q x i)) (c : ℝ) (hn : 1 ≤ Fintype.card V) :
    ∃ T, Spent S T (40 * Fintype.card V) ∧ Wire T (fun x => mismatch (P x) (Q x) < c * Nat.card V) := by
  let test := fun x i => ¬ (P x i ↔ Q x i)
  obtain ⟨T,t,bits⟩ := wires (S := S) (fun i x => test x i) 1 (fun e i =>
    gate ((p i).save e) ((q i).save e) (fun a b => a != b) (by
      intro x; by_cases hp : P x i <;> by_cases hq : Q x i <;> simp [test,hp,hq]))
  obtain ⟨U,u,big⟩ := threshold_size (ready.save t) test bits (c * Nat.card V)
  obtain ⟨D,d,out⟩ := neg big
  exact ⟨D,(t.thenPay u).join d (by omega),out.eq fun _ => not_le⟩

variable [Fintype I] [Nonempty I] [Fintype J]

noncomputable def templateCost (J I : Type) [Fintype J] [Fintype I] :=
  Fintype.card (J × J) * 40 + Fintype.card I * tableCost ((J × J) ⊕ J)

theorem template_gate (I : Type) [Fintype I] [Nonempty I] (ready : Ready S) (g : Matrix S B)
    (c : ℝ) (hn : 1 ≤ Fintype.card V) (t : J → V) :
    ∃ T, Spent S T (templateCost J I * Fintype.card V) ∧
      NamedLabels T (fun x => (template (B x) t c : V → I)) := by
  obtain ⟨T,k,bits⟩ := wires (S := S) (fun z x => near (B x) t c z = true) (40 * Fintype.card V) (by
    intro W n e z
    obtain ⟨U,u,h⟩ := close_gate (ready.save e) (fun x => B x (t z.1)) (fun x => B x (t z.2))
      (fun i => (g _ i).save e) (fun i => (g _ i).save e) c hn
    exact ⟨U,u,h.eq (by intro x; simp [near])⟩)
  obtain ⟨U,u,out⟩ := wires (S := T) (fun vi : V × I => fun x => template (B x) t c vi.1 = vi.2)
    (tableCost ((J × J) ⊕ J)) (by
      intro W n e vi
      let Z := fun x => Sum.elim (near (B x) t c) (fun i => decide (B x (t i) vi.1))
      have all : ∀ i, Wire W (fun x => Z x i = true) := by
        rintro (a|i)
        · exact (bits a).save e
        · exact ((g (t i) vi.1).save (k.thenPay e)).eq (by intro x; simp [Z])
      exact table (ready.save (k.thenPay e)) Z all (fun z =>
        decode (fun a => z (.inl a)) (fun i => z (.inr i)) = vi.2))
  rw [Fintype.card_prod] at u
  exact ⟨U,k.join u (le_of_eq (by unfold templateCost; ring)),fun v i => out (v,i)⟩

noncomputable def rowCost (I : Type) [Fintype I] :=
  Fintype.card I * (40 + tableCost I)

theorem row_gate (ready : Ready S) (g : Matrix S B) {f : X → V → I} (names : NamedLabels S f)
    (c : ℝ) (hn : 1 ≤ Fintype.card V) :
    ∃ T, Spent S T (rowCost I * Fintype.card V ^ 2) ∧
      Labeled T (fun x => ⟨decodeRows (B x) (f x) c,f x⟩) := by
  let Z := fun x i a => decide (mismatch (B x i) (fun v => f x v = a) < c * Nat.card V)
  obtain ⟨T,t,bits⟩ := wires (S := S) (fun ia : V × I => fun x => Z x ia.1 ia.2 = true)
    (40 * Fintype.card V) (by
      intro U n e ia
      obtain ⟨W,w,out⟩ := close_gate (ready.save e) (fun x => B x ia.1) (fun x v => f x v = ia.2)
        (fun v => (g _ v).save e) (fun v => (names v ia.2).save e) c hn
      exact ⟨W,w,out.eq (by intro x; simp [Z])⟩)
  obtain ⟨U,u,row⟩ := wires (S := T) (fun ia : V × I => fun x => decodeRows (B x) (f x) c ia.1 = ia.2)
    (tableCost I) (by
      intro U n e ia
      obtain ⟨W,w,out⟩ := table (ready.save (t.thenPay e)) (fun x => Z x ia.1)
        (fun a => (bits (ia.1,a)).save e) (fun z => pick (fun a => z a = true) = ia.2)
      exact ⟨W,w,out.eq (by intro x; simp [Z,decodeRows])⟩)
  rw [Fintype.card_prod] at t u
  refine ⟨U,t.join u ?_,fun i a => row (i,a),names.save (t.thenPay u)⟩
  unfold rowCost
  linarith only [Nat.mul_le_mul_left (Fintype.card V * Fintype.card I * tableCost I) hn]

end DenseHC.Factor.Circuit
