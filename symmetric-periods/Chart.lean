module

public import Cyclic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section
namespace SymmetricPeriods
open Finset

variable {p q h : ℕ}

private theorem moves (hp : 0 < p) (cop : Nat.Coprime q p)
    (f : ZMod p → Bool) (live : ∃ x y, f x ≠ f y) (e : Equiv.Perm (ZMod p)) :
    ∃ i : ℕ, f (e ↑(i+q)) ≠ f (e ↑i) := by
  have : NeZero p := ⟨hp.ne'⟩
  by_contra! same
  have step (n : ℕ) : f (e ↑(n*q)) = f (e 0) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, same, ih]
  have all (x : ZMod p) : f x = f (e 0) := by
    have hit := step (e.symm x * (q : ZMod p)⁻¹).val
    rwa [Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (q : ZMod p),
      ZMod.coe_mul_inv_eq_one q cop, mul_one, e.apply_symm_apply] at hit
  obtain ⟨x, y, ne⟩ := live
  exact ne ((all x).trans (all y).symm)

variable {I A : Type} [DecidableEq I] [Fintype I] [Fintype A]

/-- A common baseline bit permits either translation or reflection of the
    weight. In fact any permutation of the residues is allowed. The decoder
    only sees the individual remainders, whose moduli may be different. -/
theorem chart_capacity (hp : 0 < p) (pos : 0 < q) (cop : Nat.Coprime q p)
    (f : ZMod p → Bool) (live : ∃ x y, f x ≠ f y) (e : Equiv.Perm (ZMod p))
    (d : A → ℕ) (orders : ∀ a, d a ∣ q) (w : A → I → ℕ) (g : (A → ℕ) → Bool)
    (decode : ∀ B : Finset I, f (e ↑B.card) = g (fun a => (∑ i ∈ B, w a i) % d a))
    (fit : q*h+(p-1) ≤ Fintype.card I) : 2^h ≤ q^Fintype.card A := by
  classical
  let K := AlgebraicClosure ℚ
  have : NeZero (q : K) := ⟨Nat.cast_ne_zero.mpr pos.ne'⟩
  obtain ⟨ζ, root⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K q
  apply cyclic_capacity root pos hp w (fun y => ((g fun a => (y a).val % d a).toNat : K))
    (fun n => ((f (e ↑n)).toNat : K)) _ _ _ fit
  · intro B
    simp only [decode, residue, Nat.mod_mod_of_dvd _ (orders _)]
  · intro i
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  · obtain ⟨i, hi⟩ := moves hp cop f live e
    refine ⟨i, ?_⟩
    revert hi
    cases f (e ↑(i+q)) <;> cases f (e ↑i) <;> simp

/-- Explicit linear obstruction, also valid for zero measurements and q = 1. -/
theorem chart_size (hp : 0 < p) (pos : 0 < q) (cop : Nat.Coprime q p)
    (f : ZMod p → Bool) (live : ∃ x y, f x ≠ f y) (e : Equiv.Perm (ZMod p))
    (d : A → ℕ) (orders : ∀ a, d a ∣ q) (w : A → I → ℕ) (g : (A → ℕ) → Bool)
    (decode : ∀ B : Finset I, f (e ↑B.card) = g (fun a => (∑ i ∈ B, w a i) % d a)) :
    Fintype.card I < q*(q*Fintype.card A+1)+(p-1) := by
  by_contra! fit
  have lower := chart_capacity hp pos cop f live e d orders w g decode fit
  have upper := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := q)).le (Fintype.card A)
  rw [← pow_mul] at upper
  exact Nat.not_lt_of_ge (lower.trans upper) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

end SymmetricPeriods
