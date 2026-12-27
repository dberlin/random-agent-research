module

public import Wires4

/-! A bounded-arity gate is read by a disjoint list of minterms. The list is
shared by all its destinations. A complemented occurrence selects the false
rows of the truth table rather than complementing the individual minterms. -/

@[expose] public section

namespace SelectiveLookup.Arity

open Finset
noncomputable section

variable {b B f : ℕ}

/-- Shorter truth tables may ignore arguments (a table variable always exists). -/
inductive Gate (b B f : ℕ) where
  | ordinary (g : BottomGate b B)
  | table (args : Fin f → Var b B) (accept : Word f → Bool)

def Gate.val (x : LookupInput b B) : Gate b B f → Bool
  | .ordinary g => g.val x
  | .table a h => h fun i => (a i).val x

abbrev width (f : ℕ) := Fintype.card (Word f)

theorem width_eq (f : ℕ) : width f = 2 ^ f := by simp [width, Word]

theorem width_pos (f : ℕ) : 0 < width f := Fintype.card_pos

def label (f : ℕ) : Fin (width f) ≃ Word f := (Fintype.equivFin _).symm

def zeroSlot (f : ℕ) : Fin (width f) := ⟨0, width_pos f⟩

def Gate.row (t : Fin (width f)) : Gate b B f → BottomGate b B
  | .ordinary g => g
  | .table a _ => ⟨true, List.ofFn fun i => (a i, !(label f t i))⟩

theorem row_true (a : Fin f → Var b B) (h : Word f → Bool) (t : Fin (width f))
    (x : LookupInput b B) :
    ((Gate.table a h).row t).val x = true ↔ label f t = fun i => (a i).val x := by
  simp only [Gate.row, BottomGate.val, ite_true, List.all_eq_true, List.mem_ofFn]
  constructor
  · intro H
    funext i
    have e := H _ ⟨i, rfl⟩
    cases hi : label f t i <;> cases ha : (a i).val x <;> simp [hi, ha] at e ⊢
  · rintro e _ ⟨i, rfl⟩
    simp [e]

/-- One slot for a non-bottom pin or an ordinary gate; every other slot is a
constant. For a truth table, wire only those rows with the desired polarity. -/
def expandPin (g : ℕ → Gate b B f) (t : Fin (width f)) (p : Pin) : Pin :=
  match p with
  | .wire 0 i neg =>
    match g i with
    | .ordinary _ => if t = zeroSlot f then .wire 0 (i * width f + t.val) neg else .const false
    | .table _ h => if h (label f t) != neg then .wire 0 (i * width f + t.val) false else .const false
  | p => if t = zeroSlot f then p else .const false

def selected (g : ℕ → Gate b B f) (x : LookupInput b B) (p : Pin) : Fin (width f) :=
  match p with
  | .wire 0 i _ =>
    match g i with
    | .table a _ => (label f).symm fun j => (a j).val x
    | .ordinary _ => zeroSlot f
  | _ => zeroSlot f

structure Related (g : ℕ → Gate b B f) (x : LookupInput b B) (v w : ℕ → ℕ → Bool) : Prop where
  original : ∀ i, v 0 i = (g i).val x
  rows : ∀ i (t : Fin (width f)), w 0 (i * width f + t.val) = ((g i).row t).val x
  upper : ∀ l i, w (l + 1) i = v (l + 1) i

theorem expandPin_val {g : ℕ → Gate b B f} {x : LookupInput b B} {v w : ℕ → ℕ → Bool}
    (hv : Related g x v w) (p : Pin) (t : Fin (width f)) :
    (expandPin g t p).val w = if t = selected g x p then p.val v else false := by
  cases p with
  | const c => by_cases ht : t = zeroSlot f <;> simp [expandPin, selected, ht, Pin.val]
  | wire l i neg =>
    cases l with
    | succ l =>
      by_cases ht : t = zeroSlot f <;> simp [expandPin, selected, ht, Pin.val, hv.upper]
    | zero =>
      cases hi : g i with
      | ordinary a =>
        have hw := hv.rows i t
        rw [hi, Gate.row] at hw
        by_cases ht : t = zeroSlot f
        · simp only [expandPin, selected, hi, ite_eq_left ht, Pin.val, hw, hv.original, Gate.val]
        · simp [expandPin, selected, hi, ht, Pin.val]
      | table a h =>
        let u : Word f := fun j => (a j).val x
        have hr : w 0 (i * width f + t.val) = true ↔ label f t = u := by
          rw [hv.rows, hi, row_true]
        rw [show selected g x (.wire 0 i neg) = (label f).symm u by simp [selected, hi, u]]
        by_cases ht : t = (label f).symm u
        · have hu : label f t = u := by rw [ht, Equiv.apply_symm_apply]
          rw [ite_eq_left ht, Pin.val, hv.original, hi, Gate.val]
          change (expandPin g t (.wire 0 i neg)).val w = (h u != neg)
          have hw := hr.mpr hu
          simp only [expandPin, hi, hu]
          split
          · rename_i hy
            rw [Pin.val, hw, hy]
            decide
          · rename_i hn
            exact (Bool.eq_false_iff.mpr hn).symm
        · have hn : label f t ≠ u := by
            intro htu
            exact ht (by rw [← htu, Equiv.symm_apply_apply])
          rw [ite_eq_right ht]
          simp only [expandPin, hi]
          have hw := Bool.eq_false_iff.mpr (mt hr.mp hn)
          split
          · rw [Pin.val, hw]
            decide
          · rfl

/-- Express the three rule families on blocks of slots, without changing the
threshold, symmetric counting function, coefficients, or ambient group. -/
def expandRule {n m : ℕ} (e : Fin m ≃ Fin n × Fin (width f)) : Rule n → Rule m
  | .threshold a θ => .threshold (fun j => a (e j).1) θ
  | .symmetric h => .symmetric h
  | .group G inst fin c a S => .group G inst fin c (fun j => a (e j).1) S

theorem expandRule_order {n m q : ℕ} (e : Fin m ≃ Fin n × Fin (width f)) (r : Rule n) :
    (expandRule e r).OrderLe q ↔ r.OrderLe q := by cases r <;> rfl

private theorem sum_slots {n m : ℕ} (e : Fin m ≃ Fin n × Fin (width f))
    (z : Fin n → Fin (width f)) (v : Fin n → Bool) {G : Type*} [AddCommMonoid G]
    (a : Fin n → G) :
    (∑ j, if (if (e j).2 = z (e j).1 then v (e j).1 else false) then a (e j).1 else 0) =
      ∑ i, if v i then a i else 0 := by
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Equiv.apply_symm_apply]
  rw [sum_eq_single (z i)]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem expandRule_val {n m : ℕ} (e : Fin m ≃ Fin n × Fin (width f)) (r : Rule n)
    (z : Fin n → Fin (width f)) (v : Fin n → Bool) :
    (expandRule e r).val (fun j => if (e j).2 = z (e j).1 then v (e j).1 else false) =
      r.val v := by
  cases r with
  | threshold a θ => simp only [expandRule, Rule.val, sum_slots e z v a]
  | group G inst fin c a S =>
    classical
    exact congrArg (fun y => decide (c + y ∈ S)) (sum_slots e z v a)
  | symmetric h =>
    simp only [expandRule, Rule.val, card_filter]
    exact congrArg h (sum_slots e z v (fun _ => (1 : ℕ)))

end
end SelectiveLookup.Arity
