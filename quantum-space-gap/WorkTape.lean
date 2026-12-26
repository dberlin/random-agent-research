module
public import DensityTape

/-! A finite program for two semi-infinite work tapes (Say, Definition 4,
with unrestricted complex amplitudes). The cap is a parameter of the
simulation, never of the transition tables. -/

@[expose] public section
namespace QuantumSpaceGap
open Matrix ComplexOrder CappedInstrument
open scoped Kronecker
noncomputable section

namespace WorkMachine

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev LocalOp (r : ℕ) := Matrix (Bits r × Bool) (Bits r × Bool) ℂ

/-- Only nonterminal states need transition tables. -/
inductive Control (states : ℕ) where
  | active (state : Fin states)
  | accept
  | reject

structure Instruction (states alphabet : ℕ) where
  next : Control states
  write : Fin alphabet
  input : Motion
  work : Motion
  quantum : Motion

end WorkMachine

open WorkMachine in
/-- The measured outcome controls the classical instruction; the Kraus index
is hidden. Families of different sizes may be padded by zero operators.
Work positions are natural numbers, with subtraction truncated at zero
(the attempted move to the left of cell zero is unused in Say's model). -/
structure WorkMachine (α : Type) [Fintype α] where
  states : ℕ
  alphabet : ℕ
  outcomes : ℕ
  rank : ℕ
  register : ℕ
  register_pos : 0 < register
  start : Fin states
  blank : Fin alphabet
  initialOutcome : Fin outcomes
  kraus : Fin states → Cell α → Fin alphabet → Fin outcomes → Fin rank → LocalOp register
  complete : ∀ c s x, ∑ a, ∑ b, (kraus c s x a b)ᴴ * kraus c s x a b = 1
  classical : Fin states → Cell α → Fin alphabet → Fin outcomes → Instruction states alphabet
  leftMarker : ∀ c x a, (classical c none x a).input ≠ .left
  rightMarker : ∀ c x a, (classical c (some none) x a).input ≠ .right

namespace WorkMachine

/-! ## Quantum tape -/

/-- The numbering of basis states is independent of the head position. -/
def basis (r S : ℕ) : Bits r × Bits S ≃ Fin (2 ^ (r + S)) :=
  Fintype.equivFinOfCardEq (by simp [Bits, Nat.pow_add])

abbrev Rest {S : ℕ} (p : Fin S) := {i : Fin S // i ≠ p} → Bool

def focus (r : ℕ) {S : ℕ} (p : Fin S) :
    Fin (2 ^ (r + S)) ≃ (Bits r × Bool) × Rest p :=
  (basis r S).symm.trans ((Equiv.prodCongr (Equiv.refl (Bits r))
    (Equiv.piSplitAt p (fun _ => Bool))).trans (Equiv.prodAssoc _ _ _).symm)

/-- Tensor with the identity on the unscanned qubits, then restore the
fixed numbering. This acts on the whole system, including entangled states. -/
def atHead {r S : ℕ} (p : Fin S) : LocalOp r →+ Density (2 ^ (r + S)) where
  toFun A := (A ⊗ₖ (1 : Matrix (Rest p) (Rest p) ℂ)).submatrix (focus r p) (focus r p)
  map_zero' := by simp only [zero_kronecker, submatrix_zero, Pi.zero_apply]
  map_add' A B := by simp only [add_kronecker, submatrix_add, Pi.add_apply]

theorem atHead_apply {r S : ℕ} (p : Fin S) (A : LocalOp r) (u v : Bits r) (x y : Bits S) :
    atHead p A (basis r S (u,x)) (basis r S (v,y)) =
      if (fun i : {i // i ≠ p} => x i.val) = (fun i => y i.val) then
        A (u,x p) (v,y p) else 0 := by
  change A (focus r p (basis r S (u,x))).1 (focus r p (basis r S (v,y))).1 *
    (1 : Matrix (Rest p) (Rest p) ℂ) (focus r p (basis r S (u,x))).2
      (focus r p (basis r S (v,y))).2 = _
  simp [focus, Matrix.one_apply]

private theorem atHead_square {r S : ℕ} (p : Fin S) (A : LocalOp r) :
    (atHead p A)ᴴ * atHead p A = atHead p (Aᴴ * A) := by
  let I := (1 : Matrix (Rest p) (Rest p) ℂ)
  let e := focus r p
  change ((A ⊗ₖ I).submatrix e e)ᴴ * (A ⊗ₖ I).submatrix e e = ((Aᴴ * A) ⊗ₖ I).submatrix e e
  rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
    ← mul_kronecker_mul, show Iᴴ * I = I by simp [I]]

theorem atHead_complete {r S o k : ℕ} (p : Fin S) (K : Fin o → Fin k → LocalOp r)
    (h : ∑ a, ∑ b, (K a b)ᴴ * K a b = 1) :
    ∑ a, ∑ b, (atHead p (K a b))ᴴ * atHead p (K a b) = 1 := by
  simp only [atHead_square, ← map_sum, h]
  change ((1 : LocalOp r) ⊗ₖ (1 : Matrix (Rest p) (Rest p) ℂ)).submatrix
    (focus r p) (focus r p) = 1
  rw [one_kronecker_one, submatrix_one_equiv]

/-- The pure all-zero state, not the maximally mixed state. -/
def zeroState (r S : ℕ) : Density (2 ^ (r + S)) :=
  diagonal fun i => if i = basis r S (fun _ => false, fun _ => false) then 1 else 0

/-! ## Classical tape and routing -/

variable {α : Type} [Fintype α] (M : WorkMachine α)

def d (S : ℕ) := M.states * M.outcomes * S ^ 2 * M.alphabet ^ S
def q (S : ℕ) := 2 ^ (M.register + S)

/-- Control, last measured outcome, classical and quantum head positions,
then the classical contents. The input position belongs to the outer tape. -/
abbrev Config (S : ℕ) :=
  (Fin M.states × Fin M.outcomes) × (Fin S × Fin S) × (Fin S → Fin M.alphabet)

def encode (S : ℕ) : M.Config S ≃ Fin (M.d S) :=
  Fintype.equivFinOfCardEq (by simp [Config, d, pow_two, Nat.mul_assoc])

def advance (i : ℕ) : Motion → ℕ
  | .left => i - 1
  | .stay => i
  | .right => i + 1

def instruction {S : ℕ} (s : Cell α) (z : M.Config S) (a : Fin M.outcomes) :
    Instruction M.states M.alphabet :=
  M.classical z.1.1 s (z.2.2 z.2.1.1) a

/-- A new cell is charged on moving onto it, even on a halting step. -/
def route {S : ℕ} (s : Cell α) (z : M.Config S) (a : Fin M.outcomes) : Action (M.d S) :=
  let δ := M.instruction s z a
  let i := advance z.2.1.1.val δ.work
  let j := advance z.2.1.2.val δ.quantum
  if h : i < S ∧ j < S then
    match δ.next with
    | .active c => .move δ.input (M.encode S ((c,a), (⟨i,h.1⟩, ⟨j,h.2⟩),
        Function.update z.2.2 z.2.1.1 δ.write))
    | .accept | .reject => .halt
  else .exit

def cap (S : ℕ) (hS : 1 ≤ S) : CappedInstrument α (M.d S) (M.q S) M.outcomes M.rank where
  start := M.encode S ((M.start,M.initialOutcome), (⟨0,hS⟩,⟨0,hS⟩), fun _ => M.blank)
  initial := zeroState M.register S
  positive := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    split <;> simp
  normalized := by
    change (zeroState M.register S).trace = 1
    rw [zeroState, trace_diagonal]
    simp
  kraus s c a b :=
    let z := (M.encode S).symm c
    atHead z.2.1.2 (M.kraus z.1.1 s (z.2.2 z.2.1.1) a b)
  complete s c := atHead_complete _ _ (M.complete _ s _)
  route s c a := M.route s ((M.encode S).symm c) a

theorem cap_kraus (S : ℕ) (hS : 1 ≤ S) (s : Cell α) (c : Fin M.states)
    (last a : Fin M.outcomes) (b : Fin M.rank) (i j : Fin S) (x : Fin S → Fin M.alphabet) :
    (M.cap S hS).kraus s (M.encode S ((c,last),(i,j),x)) a b =
      atHead j (M.kraus c s (x i) a b) := by
  simp only [cap, Equiv.symm_apply_apply, q]

theorem cap_exit_iff (S : ℕ) (hS : 1 ≤ S) (s : Cell α) (z : M.Config S) (a : Fin M.outcomes) :
    (M.cap S hS).route s (M.encode S z) a = .exit ↔
      S ≤ advance z.2.1.1.val (M.instruction s z a).work ∨
      S ≤ advance z.2.1.2.val (M.instruction s z a).quantum := by
  simp only [cap, Equiv.symm_apply_apply, route]
  split
  · cases (M.instruction s z a).next <;> simp <;> omega
  · simp only [true_iff]; omega

/-! ## Number of real coordinates per input cell -/

def rate := M.states * M.outcomes + M.alphabet + 2 * M.register + 4

theorem dimension_bound (S : ℕ) (hS : 1 ≤ S) :
    M.d S * (M.q S)^2 ≤ 2 ^ (M.rate * (S + 1)) := by
  have small (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  calc
    M.d S * (M.q S)^2 ≤ 2 ^ (M.states * M.outcomes) * (2 ^ S)^2 *
        (2 ^ M.alphabet)^S * (2 ^ (M.register + S))^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (small _) (Nat.pow_le_pow_left (small S) 2))
        (Nat.pow_le_pow_left (small _) S))
    _ ≤ 2 ^ (M.rate * S) := by
      simp only [← Nat.pow_mul, ← Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have hc := Nat.le_mul_of_pos_right (M.states * M.outcomes) hS
      have hr := Nat.le_mul_of_pos_right (2 * M.register) hS
      simp only [rate, Nat.add_mul]
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_succ _))

end WorkMachine
end
end QuantumSpaceGap
