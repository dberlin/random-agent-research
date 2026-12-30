module

public import DenseHCFactored
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace DenseHC
open Sum

/-- Compile an encoding with private bits and an arbitrary balanced data plane.
    The order includes all logic slots, satellites and switch vertices. -/
theorem Encoded.compile {X S B A : Type} [Fintype X] [Fintype S] [Fintype B] [Nonempty X]
    {P : (X → Bool) → Prop} {n : ℕ} (h : Encoded P n) (out : S → X × Bool)
    {go : (A → Bool) → S → B → Prop} (hg : Balanced go)
    (back : S → B → Prop) (sub : ∀ x i j, go x i j → back i j) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : (A → Bool) → DGraph V),
      Uniform G ∧ (∀ y, Hamiltonian (G y) ↔ ∃ x, P x ∧ Routing (go y) (fun s => Lit x (out s))) ∧
      Fintype.card V ≤ 4 * (Fintype.card S + n) + 3 * Fintype.card X + Fintype.card B := by
  obtain ⟨Y,O,M,fy,fo,fm,own,pin,lim,law⟩ := h
  let c : Controller S O M (X ⊕ Y) := ⟨own,pin,fun s => (inl (out s).1,(out s).2)⟩
  obtain ⟨V,fv,G,sz,hu,he⟩ := c.compile hg back sub
  simp only [Controller.cost,Fintype.card_sum] at sz
  have pos := Fintype.card_pos (α := X)
  have hv : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨V,fv,hv,G,hu,?_,by omega⟩
  intro y
  rw [he]
  constructor
  · rintro ⟨z,hz,hr⟩
    refine ⟨z ∘ inl,(law _).mpr ⟨z ∘ inr,?_⟩,hr⟩
    have ez : Sum.elim (z ∘ inl) (z ∘ inr) = z := by
      funext i
      cases i <;> rfl
    rw [ez]
    exact hz
  · rintro ⟨x,hx,hr⟩
    obtain ⟨u,hu'⟩ := (law x).mp hx
    exact ⟨Sum.elim x u,hu',hr⟩

namespace Layout
open Masks

variable {I B M T R : Type} [Fintype B] [Fintype M] [Fintype T] [Fintype R]

theorem cost_bound :
    4 * (Fintype.card (Packing.Side (M × R) ⊕ Packing.Side (M × R)) + budget M T R B) +
      3 * Fintype.card (Wires M T R B) + Fintype.card (((M × R) × Bool) ⊕ ((M × R) × Bool)) ≤
        4096 * (Fintype.card M * Fintype.card R + Fintype.card T * Fintype.card B +
          Fintype.card B + Fintype.card M + Fintype.card R + Fintype.card T + 1) := by
  simp only [Wires,Arm,Flag,Packing.Side,budget,decodeCost,lookupCost,diffCost,Port,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_unit,←Nat.mul_assoc]
  simp only [Nat.mul_assoc 15 (Fintype.card T) (Fintype.card B),
    Nat.mul_assoc 15 (Fintype.card M) (Fintype.card R)]
  omega

theorem build [Nonempty I] [Nonempty B] (l : Layout I B M T R) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : (I × B → Bool) → DGraph V),
      Uniform G ∧ (∀ x, Hamiltonian (G x) ↔ ¬Distinct x) ∧
        Fintype.card V ≤ 4096 * (Fintype.card M * Fintype.card R + Fintype.card T * Fintype.card B +
          Fintype.card B + Fintype.card M + Fintype.card R + Fintype.card T + 1) := by
  have hb : Balanced l.testGraph := l.pack.enter_balanced.parallel l.pack.enter_balanced
  obtain ⟨V,fv,hv,G,hu,he,hs⟩ := l.encoded.compile outputs hb (beside l.pack.ret l.pack.ret) l.testGraph_sub
  exact ⟨V,fv,hv,G,hu,fun x => (he x).trans (l.test_iff x),hs.trans cost_bound⟩

end Layout

theorem economical {I B M T K : Type} {a : ℕ} [Fintype B] [Fintype M] [Fintype T]
    [Fintype K] [Nonempty I] [Nonempty B] (addr : I ≃ M × M × T) (colors : T ↪ (K → Pair a))
    (positions : B ↪ (K → Bool)) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : (I × B → Bool) → DGraph V),
      Uniform G ∧ (∀ x, Hamiltonian (G x) ↔ ¬Distinct x) ∧
      Fintype.card V ≤ 4096 * (Fintype.card M * a^Fintype.card K + Fintype.card T * Fintype.card B +
        Fintype.card B + Fintype.card M + a^Fintype.card K + Fintype.card T + 1) := by
  classical
  let tags : T ↪ Address Unit K a := ⟨fun i => ((),(),colors i),by
    intro i j he
    have h := congrArg (fun u : Address Unit K a => u.2.2) he
    exact colors.injective h⟩
  let l : Layout I B M T (Unit × (K → Fin a)) := ⟨addr,productPacking tags positions⟩
  simpa only [Fintype.card_prod,Fintype.card_unit,Fintype.card_fun,Fintype.card_fin,one_mul] using l.build

end DenseHC
