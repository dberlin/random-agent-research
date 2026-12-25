module
public import SystemGenerate

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep

/-- Positive output wires, the parity register, and the number of binary XORs.
    OR with a fresh position denotes packing, not a bank of gates. -/
def toggleAux (s : ℕ) (high : Bool) : ℕ → ℕ × Bool × ℕ
  | 0 => (0, high, 0)
  | k+1 =>
    let prev := toggleAux s high k
    let wire := s.testBit k ^^ high
    let parity := prev.2.1 ^^ wire
    (if wire then prev.1 ||| 2^(k+1) else prev.1, parity, prev.2.2 + 2)

/-- Wire zero starts at the high bit and absorbs each newly written wire once. -/
theorem toggle_parity (s : ℕ) (high : Bool) :
    (toggleAux s high 0).2.1 = high ∧
    ∀ k, (toggleAux s high (k+1)).2.1 =
      ((toggleAux s high k).2.1 ^^ (s.testBit k ^^ high)) :=
  ⟨rfl, fun _ => rfl⟩

/-- Exactly the first `k` positive slots have been written; all others are clear. -/
theorem toggle_wires (s : ℕ) (high : Bool) (k : ℕ) :
    (toggleAux s high k).1.testBit 0 = false ∧
    ∀ j, (toggleAux s high k).1.testBit (j+1) =
      if j < k then s.testBit j ^^ high else false := by
  induction k with
  | zero => simp [toggleAux]
  | succ k ih =>
    obtain ⟨zero, bits⟩ := ih
    constructor
    · rw [toggleAux]
      split
      · rw [Nat.testBit_or, zero, Nat.testBit_two_pow]
        simp
      · exact zero
    · intro j
      by_cases e : k = j
      · subst j
        cases h : s.testBit k ^^ high <;>
          simp [toggleAux, h, Nat.testBit_or, bits]
      · cases h : s.testBit k ^^ high <;>
          simp [toggleAux, h, Nat.testBit_or, bits, e,
            show j < k+1 ↔ j < k by omega]

private theorem one_succ_bit (j : ℕ) : Nat.testBit 1 (j+1) = false :=
  Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))

/-- Copy the running parity into the reserved bottom slot. -/
def togglePack (p : ℕ × Bool × ℕ) : ℕ × ℕ :=
  (if p.2.1 then p.1 ||| 1 else p.1, p.2.2)

theorem toggle_bits (s : ℕ) (high : Bool) (k : ℕ) :
    (togglePack (toggleAux s high k)).1.testBit 0 = (toggleAux s high k).2.1 ∧
    ∀ j, (togglePack (toggleAux s high k)).1.testBit (j+1) =
      if j < k then s.testBit j ^^ high else false := by
  obtain ⟨zero, bits⟩ := toggle_wires s high k
  cases h : (toggleAux s high k).2.1 <;>
    simp [togglePack, h, Nat.testBit_or, zero, bits, one_succ_bit]

def toggle (n s : ℕ) : ℕ × ℕ :=
  togglePack (toggleAux s (s.testBit n) n)

theorem toggle_zero (s : ℕ) : toggle 0 s = (if s.testBit 0 then 1 else 0, 0) := by
  cases h : s.testBit 0 <;> simp [toggle, togglePack, toggleAux, h]

theorem toggle_spec (n s : ℕ) : toggle n s = (Systematic.inverse n s, 2*n) := by
  have aux (high : Bool) (k : ℕ) :
      togglePack (toggleAux s high k) = (Systematic.inverseAux s high k, 2*k) := by
    induction k with
    | zero => cases high <;> simp [togglePack, toggleAux, Systematic.inverseAux]
    | succ k ih =>
      have prev := congrArg Prod.fst ih
      change (togglePack (toggleAux s high k)).1 = Systematic.inverseAux s high k at prev
      obtain ⟨z, bits⟩ := toggle_bits s high (k+1)
      obtain ⟨z', bits'⟩ := toggle_bits s high k
      apply Prod.ext
      · apply Nat.eq_of_testBit_eq
        intro i
        simp only [Systematic.inverseAux, ← prev]
        cases i with
        | zero =>
          rw [z, (toggle_parity s high).2 k]
          split
          · next h =>
              rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, z', h]
              simp
          · next h => simp [h, z']
        | succ j =>
          by_cases e : k = j
          · subst j
            cases h : s.testBit k ^^ high <;>
              simp [bits, bits', h, Nat.testBit_xor, one_succ_bit]
          · cases h : s.testBit k ^^ high <;>
              simp [bits, bits', Nat.testBit_xor, one_succ_bit, e,
                show j < k+1 ↔ j < k by omega]
      · have cost := congrArg Prod.snd ih
        change (toggleAux s high k).2.2 = 2*k at cost
        change (toggleAux s high k).2.2 + 2 = 2*(k+1)
        omega
  exact aux (s.testBit n) n

#check toggle_parity
#print axioms toggle_parity
#check toggle_wires
#print axioms toggle_wires
#check toggle_bits
#print axioms toggle_bits
#check toggle_zero
#print axioms toggle_zero

#check toggle_spec
#print axioms toggle_spec
end PartialComposition.Secret.Linear.Sweep
