module

public import AtomIteration
import all UnorderedGap

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Exec Finset

/-- Read the coefficients from the numeral in increasing bit order.
    Reduce both the power and the running sum, not just the output. -/
def residue (p a x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (residue p a x i + (x.testBit i).toNat * (a^i % p)) % p

lemma residue_lt {p : ℕ} (hp : 0 < p) (a x i : ℕ) : residue p a x i < p := by
  cases i with
  | zero => exact hp
  | succ i => exact Nat.mod_lt _ hp

private lemma cast_residue (p a x L : ℕ) :
    (residue p a x L : ZMod p) = (binPoly p L x).eval (a : ZMod p) := by
  induction L with
  | zero => simp [residue,binPoly]
  | succ L ih =>
    rw [residue,ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod,Nat.cast_pow,ih]
    unfold binPoly
    rw [sum_range_succ,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X]

variable {X : Type} {Γ : X → Env} {p a x L : X → ℕ}

lemma digit_code (hx : N Γ x) (hi : N Γ L) : N Γ (fun y => ((x y).testBit (L y)).toNat) := by
  have k := hi.pow2 (hx.add (N.const 1))
  refine ((hx.div k).mod (N.const 2)).congr fun y => ?_
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have e : x y / min (2 ^ L y) (x y + 1) = x y / 2 ^ L y := by
    rcases le_total (2 ^ L y) (x y + 1) with le|le
    · rw [min_eq_left le]
    rw [min_eq_right le,Nat.div_eq_of_lt (Nat.lt_succ_self _),Nat.div_eq_of_lt le]
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one (x y / 2 ^ L y) with h|h <;> rw [h] <;> rfl

lemma residue_code (hp : N Γ p) (ha : N Γ a) (hx : N Γ x) (hL : N Γ L)
    (pos : ∀ y, 0 < p y) : N Γ (fun y => residue (p y) (a y) (x y) (L y)) := by
  refine iterate_code hL hp (fun y => residue (p y) (a y) (x y)) (N.const 0)
    (fun y _ _ => (residue_lt (pos y) _ _ _).le) ?_
  intro Y ρ f i under index old
  have power := modpow_code (under.lift ha) (under.lift hp) index (fun y => pos (f y))
  have digit := digit_code (under.lift hx) index
  exact (old.add (digit.mul power)).mod (under.lift hp)

end Multi.UnorderedGap.Atoms
