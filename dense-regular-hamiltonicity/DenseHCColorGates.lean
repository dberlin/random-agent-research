module

public import DenseHCProbeGates

@[expose] public section

namespace DenseHC.Factor.Circuit
open Finset Profile
open scoped Classical

variable {X V I B : Type} [Fintype V] {S : Env X} {p : X → Labels V I}
  {G : X → DGraph V} {Z : X → B → V → Prop}

theorem incidence (ready : Ready S) (names : Named S Z) (t : B)
    (P : X → V → Prop) (h : ∀ i, Wire S (fun x => P x i)) :
    ∃ T, Spent S T (2 * Fintype.card V) ∧ Wire T (fun x => ∃ i, Z x t i ∧ P x i) := by
  obtain ⟨T,k,bits⟩ := wires (S := S) (fun i x => Z x t i ∧ P x i) 1
    (fun e i => conj ((names t i).save e) ((h i).save e))
  obtain ⟨U,u,w⟩ := any_of (ready.save k) bits
  exact ⟨U,k.join u (by omega),w⟩

omit [Fintype V] in
theorem check_bit {P : Test X} (w : Wire S P) (b : Bool) :
    ∃ T, Spent S T 1 ∧ Wire T (fun x => decide (P x) = b) := selected_unary w (· = b)

theorem slot_match (ready : Ready S) (g : Matrix S G) (names : Named S Z) (i : V) (t : B)
    (a b c : Bool) :
    ∃ T, Spent S T (4 * Fintype.card V + 5) ∧ Wire T (fun x =>
      decide (Z x t i) = a ∧ @decide (∃ j, Z x t j ∧ G x i j) (Classical.propDecidable _) = b ∧
        @decide (∃ j, Z x t j ∧ G x j i) (Classical.propDecidable _) = c) := by
  obtain ⟨T,k,out⟩ := incidence ready names t (fun x j => G x i j) (fun j => g i j)
  obtain ⟨U,u,inn⟩ := incidence (ready.save k) (names.save k) t (fun x j => G x j i)
    (fun j => (g j i).save k)
  obtain ⟨D,d,ok₁⟩ := check_bit inn c
  obtain ⟨E,e,ok₂⟩ := check_bit (out.save (u.thenPay d)) b
  obtain ⟨F,f,both⟩ := conj ok₂ (ok₁.save e)
  have prev := (((k.thenPay u).thenPay d).thenPay e).thenPay f
  obtain ⟨H,h,ok₃⟩ := check_bit ((names t i).save prev) a
  obtain ⟨W,w,all⟩ := conj ok₃ (both.save h)
  exact ⟨W,(prev.thenPay h).join w (by omega),all⟩

variable [Fintype B]

theorem color_match (ready : Ready S) (g : Matrix S G) (l : Labeled S p) (names : Named S Z)
    (i : V) (c : Profile.Color I B) :
    ∃ T, Spent S T (Fintype.card B * (4 * Fintype.card V + 6) + 2) ∧
      Wire T (fun x => color (G x) (p x) (Z x) i = c) := by
  rcases c with ⟨r,s,a,b,c⟩
  let P := fun t x => decide (Z x t i) = a t ∧
    @decide (∃ j, Z x t j ∧ G x i j) (Classical.propDecidable _) = b t ∧
    @decide (∃ j, Z x t j ∧ G x j i) (Classical.propDecidable _) = c t
  obtain ⟨T,k,bits⟩ := wires (S := S) P (4 * Fintype.card V + 5)
    (fun e t => slot_match (ready.save e) (g.save e) (names.save e) i t (a t) (b t) (c t))
  obtain ⟨U,u,slotsMatch⟩ := all_of (ready.save k) bits
  obtain ⟨D,d,w⟩ := conj ((l.2 i s).save (k.thenPay u)) slotsMatch
  obtain ⟨W,z,out⟩ := conj ((l.1 i r).save ((k.thenPay u).thenPay d)) w
  refine ⟨W,((k.thenPay u).thenPay d).join z (le_of_eq (by ring)),out.eq ?_⟩
  intro x
  simp only [P,color,Prod.mk.injEq,funext_iff,forall_and]

theorem color_threshold (ready : Ready S) (g : Matrix S G) (l : Labeled S p) (names : Named S Z)
    (hn : 1 ≤ Fintype.card V) (c : Profile.Color I B) (j : ℕ) :
    ∃ T, Spent S T ((10 * Fintype.card B + 40) * Fintype.card V ^ 2) ∧
      Wire T (fun x => j ≤ (univ.filter fun i => color (G x) (p x) (Z x) i = c).card) := by
  let P := fun i x => color (G x) (p x) (Z x) i = c
  obtain ⟨T,k,bits⟩ := wires (S := S) P (Fintype.card B * (4 * Fintype.card V + 6) + 2)
    (fun e i => color_match (ready.save e) (g.save e) (l.save e) (names.save e) i c)
  obtain ⟨U,u,out⟩ := threshold (ready.save k) P univ (fun i _ => bits i) j
  rw [card_univ] at u
  refine ⟨U,k.join u ?_,out.eq (by intro x; rw [count_filter])⟩
  linarith only [Nat.mul_le_mul_left (Fintype.card V * Fintype.card B) hn,
    Nat.mul_le_mul_left (Fintype.card V) hn,hn]

end DenseHC.Factor.Circuit
