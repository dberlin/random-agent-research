module

public import PayloadGatesTable

@[expose] public section
namespace AdaptiveMCSP

variable {D : Type} {U : Bank D} {N X R : ℕ}

private def paddedBit (b : Fin N → Bool) (j : ℕ) : Bool :=
  if hj : j < N then b ⟨j, hj⟩ else false

/-- After `k` stages the displacement is the low `k` bits of the address. -/
private def shiftRow (b : Fin N → Bool) (a : D → Fin X) (k j : ℕ) : Wire D :=
  fun x => paddedBit b ((a x).val % 2 ^ k + j)

private theorem shiftRow_cost (b : Fin N → Bool) (a : D → Fin X)
    (hz : (fun _ => false) ∈ U) (ho : (fun _ => true) ∈ U) (k : ℕ)
    (ha : ∀ j < k, (fun x => (a x).val.testBit j) ∈ U) :
    Cost U (k * (1 + N * 3)) (Set.range (fun j : Fin N => shiftRow b a k j.val)) := by
  induction k with
  | zero =>
    apply Cost.free
    rintro _ ⟨j, rfl⟩
    have e : shiftRow b a 0 j.val = fun _ => b j := by
      funext x
      simp [shiftRow, paddedBit, Nat.mod_one, j.isLt]
    change shiftRow b a 0 j.val ∈ U
    rw [e]
    cases b j <;> assumption
  | succ k ih =>
    rw [Nat.succ_mul]
    apply (ih (fun j hj => ha j (by omega))).keep.trans
    let c : Wire D := fun x => (a x).val.testBit k
    have hc : c ∈ U ∪ Set.range (fun j : Fin N => shiftRow b a k j.val) :=
      Or.inl (ha k (by omega))
    apply (Step.neg hc).cost.keep.trans
    let V := (U ∪ Set.range (fun j : Fin N => shiftRow b a k j.val)) ∪
      ({fun x => !(c x)} : Bank D)
    have prev (j : ℕ) : shiftRow b a k j ∈ V := by
      by_cases hj : j < N
      · exact Or.inl (Or.inr ⟨⟨j, hj⟩, rfl⟩)
      · have e : shiftRow b a k j = fun _ => false := by
          funext x
          exact dite_eq_right (by omega : ¬ (a x).val % 2 ^ k + j < N)
        rw [e]
        exact Or.inl (Or.inl hz)
    rw [show N * 3 = Fintype.card (Fin N) * 3 by simp]
    apply Cost.all
    intro j
    have e : shiftRow b a (k + 1) j.val = fun x =>
        (c x && shiftRow b a k (2 ^ k + j.val) x) || (!c x && shiftRow b a k j.val x) := by
      funext x
      unfold shiftRow c
      rw [pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one ((a x).val / 2 ^ k) with h | h <;>
        simp [h, Nat.add_assoc]
    rw [e]
    have h₁ : c ∈ V := Or.inl hc
    have h₀ : (fun x => !(c x)) ∈ V := Or.inr rfl
    apply ((Step.conj h₁ (prev (2 ^ k + j.val))).cost.join
      (Step.conj h₀ (prev j.val)).cost).trans (m := 1)
    apply Step.cost
    exact Step.disj (Or.inl rfl) (Or.inr rfl)

/-- One shared negation and at most three gates per position per bit.
The width can be chosen to suit the given encoding, including width zero. -/
theorem windowShift_cost (b : Fin (X + R) → Bool) (a : D → Fin X) (w : ℕ)
    (hx : X ≤ 2 ^ w) (hz : (fun _ => false) ∈ U) (ho : (fun _ => true) ∈ U)
    (ha : ∀ j < w, (fun x => (a x).val.testBit j) ∈ U) :
    Cost U (w * (1 + (X + R) * 3)) (Set.range (fun i x => b (windowIndex (a x) i))) := by
  apply (shiftRow_cost b a hz ho w ha).mono Set.Subset.rfl le_rfl
  rintro _ ⟨i, rfl⟩
  refine ⟨⟨i.val, by omega⟩, ?_⟩
  funext x
  simp [shiftRow, Nat.mod_eq_of_lt (lt_of_lt_of_le (a x).isLt hx), paddedBit,
    show (a x).val + i.val < X + R by omega, windowIndex]

variable {G L h r Y t : ℕ}

/-- Charge extraction once, retaining the constants and selector wires for the payload. -/
theorem payloadTable_shift_cost (P : Type) {S : Bank (Address X Y P)}
    (b : Fin (X + G * r) → Bool) (s : ColumnSelector G L h Y) (A : ColumnPayload G L r h)
    (code : Fin L ↪ (Fin t → Bool)) (hl : 0 < L)
    (hz : (fun _ => false) ∈ S) (ho : (fun _ => true) ∈ S)
    (hj : ∀ g i, (fun x => code (s x.1.2 g).1 i) ∈ S)
    (hw : ∀ g i, (fun x => (s x.1.2 g).2 i) ∈ S)
    (ha : ∀ j < X.log2 + 1, (fun x => x.1.1.val.testBit j) ∈ S) :
    Cost S ((X.log2 + 1) * (1 + (X + G * r) * 3) +
      (G * ((2 ^ h - 1) * 4) + G * L * (2 * t) + G * (L * 2 ^ h) +
      G * r * (L - 1) + 5 * (G * r))) {payloadTable P b s A} := by
  apply (windowShift_cost b (fun x : Address X Y P => x.1.1) _ Nat.lt_log2_self.le hz ho ha).keep.trans
  exact payloadTable_cost P b s A code hl (Or.inl hz) (Or.inl ho)
    (fun g i => Or.inl (hj g i)) (fun g i => Or.inl (hw g i))
    (fun i => Or.inr (Set.mem_range_self i))

#check windowShift_cost
#print axioms windowShift_cost
#check payloadTable_shift_cost
#print axioms payloadTable_shift_cost
end AdaptiveMCSP
