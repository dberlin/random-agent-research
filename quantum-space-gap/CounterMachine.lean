module
public import TypedTM

/-! Counter machines: finite control, finitely many registers holding
natural numbers, a two-way read-only input head. The control sees which
registers are zero and how they compare, and updates every register by one
of a few operations. Also the binary digit arithmetic used to simulate such
a machine on a work tape. -/

@[expose] public section
namespace QuantumSpaceGap
open WorkMachine CappedInstrument

/-- Three-way comparison of naturals. -/
def ord (a b : ℕ) : Ordering := if a < b then .lt else if a = b then .eq else .gt

/-- Zero tests and pairwise comparisons of the registers. -/
abbrev Tests (ι : Type) := (ι → Bool) × (ι → ι → Ordering)

def tests {ι : Type} (v : ι → ℕ) : Tests ι :=
  (fun i => decide (v i = 0), fun i j => ord (v i) (v j))

/-- Register operations. `dec` is truncated at zero. -/
inductive Op (ι : Type) where
  | keep
  | zero
  | inc
  | dec
  | copy (j : ι)
  | add (j : ι)

def Op.apply {ι : Type} (v : ι → ℕ) (i : ι) : Op ι → ℕ
  | .keep => v i
  | .zero => 0
  | .inc => v i + 1
  | .dec => v i - 1
  | .copy j => v j
  | .add j => v i + v j

structure CAct (P : Type) (ι : Type) where
  next : Ctl P
  ops : ι → Op ι
  input : Motion
  out : Option Bool

/-- A counter machine over the input alphabet `α` with control states `P`
and `ι` registers. `out` is used by transducers only. -/
structure CM (α P : Type) (ι : Type) where
  start : P
  δ : P → Cell α → Tests ι → CAct P ι
  leftMarker : ∀ p t, (δ p none t).input ≠ .left
  rightMarker : ∀ p t, (δ p (some none) t).input ≠ .right

structure CConf (P : Type) (ι : Type) where
  ctl : Ctl P
  input : ℕ
  regs : ι → ℕ
  out : List Bool

namespace CM
variable {α P : Type} {ι : Type} (M : CM α P ι) (w : List α)

def step (c : CConf P ι) : CConf P ι :=
  match c.ctl with
  | .run p =>
    let a := M.δ p (Tape.symbol w c.input) (tests c.regs)
    { ctl := a.next
      input := advance c.input a.input
      regs := fun i => (a.ops i).apply c.regs i
      out := match a.out with
        | some b => b :: c.out
        | none => c.out }
  | .accept => c
  | .reject => c

def init : CConf P ι := ⟨.run M.start, 0, fun _ => 0, []⟩

def conf (t : ℕ) : CConf P ι := (M.step w)^[t] M.init

theorem conf_succ (t : ℕ) : M.conf w (t + 1) = M.step w (M.conf w t) :=
  Function.iterate_succ_apply' _ _ _

/-- All registers stay below `2 ^ B` during the computation on `w`. -/
def Bounded (B : ℕ) : Prop := ∀ t i, (M.conf w t).regs i < 2 ^ B

end CM

/-! ## Binary digits -/

/-- The number with the given binary digits below position `x`. -/
def val (d : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | x + 1 => val d x + 2 ^ x * (d x).toNat

theorem val_lt (d : ℕ → Bool) (x : ℕ) : val d x < 2 ^ x := by
  induction x with
  | zero => simp [val]
  | succ x ih =>
    rw [val, pow_succ]
    cases d x <;> simp <;> omega

theorem val_congr {a b : ℕ → Bool} {x : ℕ} (h : ∀ y < x, a y = b y) : val a x = val b x := by
  induction x with
  | zero => rfl
  | succ x ih => rw [val, val, ih fun y hy => h y (Nat.lt_succ_of_lt hy), h x (Nat.lt_succ_self x)]

theorem val_false (x : ℕ) : val (fun _ => false) x = 0 := by
  induction x with
  | zero => rfl
  | succ x ih => simp [val, ih]

theorem val_true (x : ℕ) : val (fun _ => true) x + 1 = 2 ^ x := by
  induction x with
  | zero => rfl
  | succ x ih => rw [val, pow_succ]; simp; omega

theorem val_zero_succ (d : ℕ → Bool) (x : ℕ) :
    decide (val d (x + 1) = 0) = (decide (val d x = 0) && !d x) := by
  have pos : 0 < 2 ^ x := Nat.two_pow_pos x
  rw [val]
  cases d x <;> simp

theorem ord_succ (a b : ℕ → Bool) (x : ℕ) :
    ord (val a (x + 1)) (val b (x + 1)) =
      if a x = b x then ord (val a x) (val b x) else if b x then .lt else .gt := by
  have ha := val_lt a x
  have hb := val_lt b x
  rw [val, val]
  generalize val a x = u at *
  generalize val b x = v at *
  generalize 2 ^ x = q at *
  unfold ord
  cases a x <;> cases b x <;> simp <;> split_ifs <;> first | rfl | omega

def xor3 (a b c : Bool) : Bool := (a != b) != c

def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- Carry into position `x` of the sum of `a`, `b` and the initial carry. -/
def carryAt (a b : ℕ → Bool) (c0 : Bool) : ℕ → Bool
  | 0 => c0
  | x + 1 => maj (a x) (b x) (carryAt a b c0 x)

/-- Digit of the sum at position `x`. -/
def sumDigit (a b : ℕ → Bool) (c0 : Bool) (x : ℕ) : Bool := xor3 (a x) (b x) (carryAt a b c0 x)

/-- Correctness of the ripple-carry adder. -/
theorem adder (a b : ℕ → Bool) (c0 : Bool) (x : ℕ) :
    val a x + val b x + c0.toNat =
      val (sumDigit a b c0) x + 2 ^ x * (carryAt a b c0 x).toNat := by
  induction x with
  | zero => simp [val, carryAt]
  | succ x ih =>
    rw [val, val, val, carryAt, sumDigit, pow_succ]
    generalize val a x = u at *
    generalize val b x = v at *
    generalize val (sumDigit a b c0) x = s at *
    generalize 2 ^ x = q at *
    generalize carryAt a b c0 x = k at *
    cases a x <;> cases b x <;> cases k <;> simp [xor3, maj] at ih ⊢ <;> omega

end QuantumSpaceGap
