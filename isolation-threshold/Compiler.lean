import Wiring

namespace Half
open Finset Filter
noncomputable section

/-- Ordinary parameters are source inputs and padded affine-hash matrices.
    The assignment bits are the tag and the separate witness blocks. -/
abbrev DataPin (n q : ℕ) := Slot n × (Fin n ⊕ (Fin (q+2) × Option (Fin q)))
abbrev SolPin (n q : ℕ) := Fin n ⊕ (Slot n × Fin q)
abbrev Pool (n q : ℕ) := Slot n → Source n q
abbrev View (n q : ℕ) := Pool n q × Assignment n (Tag q)

variable {n q : ℕ}

def assignmentBits (n q : ℕ) : Assignment n (Tag q) ≃ (SolPin n q → Bool) where
  toFun a := Sum.elim a.1 (fun i => a.2 i.1 i.2)
  invFun b := (fun i => b (.inl i), fun i j => b (.inr (i,j)))
  left_inv _ := rfl
  right_inv b := by funext i; cases i <;> rfl

def row (h : Hashes n q) (u : Source n q) (k : Fin (q+2)) : Tag q × Bool :=
  if hk : k.val < u.2.1.val then h u.2.1 u.2.2 ⟨k.val,hk⟩ else (fun _ => false, false)

def data (h : Hashes n q) (p : Pool n q) (pin : DataPin n q) : Bool :=
  match pin.2 with
  | .inl i => (p pin.1).1 i
  | .inr (k,none) => (row h (p pin.1) k).2
  | .inr (k,some i) => (row h (p pin.1) k).1 i

def pins {P W I J : Type} (param : P → I → Bool) (bits : W ≃ (J → Bool))
    (f : P × W → Bool) := (∃ i, f = fun x => param x.1 i) ∨ (∃ j, f = fun x => bits x.2 j)

abbrev ports (h : Hashes n q) := pins (data h) (assignmentBits n q)

theorem padded (h : Hashes n q) (u : Source n q) (w : Tag q) :
    keep q u.2.1.val (h u.2.1 u.2.2) w = true ↔
      ∀ k, parityDot (row h u k).1 w = (row h u k).2 := by
  rw [keep, decide_eq_true_eq]
  constructor
  · intro a k
    unfold row
    split
    · exact a _
    · simp [parityDot]
  · intro a i
    have hi := i.isLt
    have hj := u.2.1.isLt
    have h' := a ⟨i.val,by omega⟩
    simpa only [row, hi, dite_true] using h'

private theorem dot_net {X : Type} {E : (X → Bool) → Prop} (a b : X → Tag q)
    (ha : ∀ i, E (fun x => a x i)) (hb : ∀ i, E (fun x => b x i)) :
    Net E (fun x => parityDot (a x) (b x)) (1 + q * 9) := by
  let dot := fun (s : Finset (Fin q)) (x : X) =>
    decide ((∑ i ∈ s, (a x i && b x i).toNat) % 2 = 1)
  have aux (s : Finset (Fin q)) : Net E (dot s) (1+s.card * 9) := by
    induction s using Finset.induction_on with
    | empty => simpa [dot] using (Net.const (env := E) false)
    | @insert i s hi ih =>
      have e : dot (insert i s) = fun x => Bool.xor (a x i && b x i) (dot s x) := by
        funext x
        dsimp only [dot]
        rw [sum_insert hi]
        have bit (u : Bool) (t : ℕ) : decide ((u.toNat + t) % 2 = 1) =
            Bool.xor u (decide (t % 2 = 1)) := by
          cases u
          · simp
          · apply Bool.eq_iff_iff.mpr
            simp only [Bool.toNat_true, Bool.true_xor, Bool.not_eq_true',
              decide_eq_true_eq, decide_eq_false_iff_not]
            omega
        exact bit _ _
      rw [e, card_insert_of_notMem hi]
      exact ((Net.parity ((Net.wire (ha i)).both (Net.wire (hb i))) ih)).weaken (by omega)
  simpa only [dot, parityDot, card_univ, Fintype.card_fin] using aux univ

def hashCost (q : ℕ) := (q+2)*(1+q*9+1+1+1)+1

theorem hash_net (h : Hashes n q) (i : Slot n) :
    ∃ f, Net (ports h) f (hashCost q) ∧ ∀ x : View n q, f x = true ↔
      keep q (x.1 i).2.1.val (h (x.1 i).2.1 (x.1 i).2.2) (x.2.2 i) = true := by
  let check := fun (k : Fin (q+2)) (x : View n q) =>
    parityDot (row h (x.1 i) k).1 (x.2.2 i) == (row h (x.1 i) k).2
  have bit (k : Fin (q+2)) : Net (ports h) (check k) (1+q*9+1+1) := by
    exact (dot_net (E := ports h) (fun x => (row h (x.1 i) k).1) (fun x => x.2.2 i)
      (fun j => .inl ⟨(i,.inr (k,some j)),rfl⟩) (fun j => .inr ⟨.inr (i,j),rfl⟩)).agree
      (Net.wire (.inl ⟨(i,.inr (k,none)),rfl⟩))
  have c := Net.allBits check bit
  rw [Fintype.card_fin] at c
  exact ⟨_, c, fun x => by simp [check, padded]⟩

theorem need_net (h : Hashes n q) (i : Slot n) :
    Net (ports h) (fun x => need i x.2.1) 7 := by
  have tag (j : Fin n) : Net (ports h) (fun x => x.2.1 j) 1 := .wire (.inr ⟨.inl j,rfl⟩)
  have v : Net (ports h) (fun x => if i.2.2.1 then Bool.xor (x.2.1 i.1) (x.2.1 i.2.1)
      else x.2.1 i.1) 4 := by
    cases i.2.2.1
    · exact (tag _).weaken (by decide)
    · exact (tag _).parity (tag _)
  exact (v.agree (.const i.2.2.2)).neg

def slotCost (q s : ℕ) := condCost 7 (2*(s+hashCost q+1)+1) (q*(2+1)+1)

def gadgetCost (n q s : ℕ) := 4*n^2 * (slotCost q s + 1) + 1

def gadget (V : Tag n → Tag q → Prop) (h : Hashes n q) (x : View n q) :=
  valid (fun i => restricted V h (x.1 i)) (fun _ => false) x.2

/-- No auxiliary solution bits are added by compiling the verifier. -/
theorem compile {s : ℕ} {f : Tag n × Tag q → Bool} (V : Tag n → Tag q → Prop)
    (h : Hashes n q) (c : Net (joint n q) f s) (spec : ∀ x w, f (x,w) = true ↔ V x w) :
    ∃ g, Net (ports h) g (gadgetCost n q s) ∧ ∀ x, g x = true ↔ gadget V h x := by
  have slot (i : Slot n) : ∃ g, Net (ports h) g (slotCost q s) ∧ ∀ x : View n q,
      g x = true ↔ if need i x.2.1 then restricted V h (x.1 i) (x.2.2 i)
        else x.2.2 i = fun _ => false := by
    have cv := c.restrict (D := ports h) (fun x => ((x.1 i).1, x.2.2 i)) (by
      rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
      · exact .wire (.inl ⟨(i,.inl j),rfl⟩)
      · exact .wire (.inr ⟨.inr (i,j),rfl⟩))
    obtain ⟨a,ca,sa⟩ := hash_net h i
    have cz := Net.allBits (E := ports h) (fun j x => !(x.2.2 i j))
      (fun j => (Net.wire (show ports h (fun x => x.2.2 i j) from .inr ⟨.inr (i,j),rfl⟩)).neg)
    rw [Fintype.card_fin] at cz
    refine ⟨_, (need_net h i).branch (cv.both ca) cz, fun x => ?_⟩
    cases need i x.2.1 <;> simp [restricted, spec, sa, funext_iff]
  choose g cg sg using slot
  have all := Net.allBits g cg
  rw [card_slot] at all
  exact ⟨_, all, fun x => by simp only [decide_eq_true_eq, sg, gadget, valid]⟩

end
end Half
