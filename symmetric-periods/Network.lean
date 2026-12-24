module

public import GateExpansion
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
namespace SymmetricPeriods
open Finset

abbrev Signal (I : Type) := Finset I → Bool

variable {I K : Type} [DecidableEq I] [Field K] {p q b k S d : ℕ}

def literal (j : I × Bool) (B : Finset I) : Bool :=
  if j.2 then !(decide (j.1 ∈ B)) else decide (j.1 ∈ B)

theorem literal_phase (j : I × Bool) (a : K) (ha : a ^ q = 1) (pos : 0 < q) :
    Cost q 1 (fun B => a ^ (literal j B).toNat) := by
  have nz : a ≠ 0 := by
    intro h
    rw [h, zero_pow pos.ne'] at ha
    exact zero_ne_one ha
  let c := if j.2 then a else 1
  let v := if j.2 then a⁻¹ else a
  let w (i : I) := if i = j.1 then v else 1
  have hw (i) : w i ^ q = 1 := by
    simp only [w, v, ite_pow, inv_pow, ha, inv_one, one_pow, ite_self]
  have eq (B : Finset I) : a ^ (literal j B).toNat = c * ∏ i ∈ B, w i := by
    unfold w
    rw [prod_ite_eq' B j.1 (fun _ => v)]
    cases h : j.2 <;> by_cases hi : j.1 ∈ B <;> simp [literal, c, v, h, hi, nz]
  simp only [eq]
  exact Cost.atom c w hw

theorem literal_cost {ζ : K} (root : IsPrimitiveRoot ζ q) (hq : 1 < q) (j : I × Bool) :
    Cost q 2 (fun B => ((literal j B).toNat : K)) := by
  have ne := sub_ne_zero.mpr (root.ne_one hq)
  have h := (Cost.const (I := I) (q := q) ((ζ-1)⁻¹)).mul
    ((literal_phase j ζ root.pow_eq_one (by omega)).add (Cost.const (-1)))
  have eq (B : Finset I) : ((literal j B).toNat : K) = (ζ-1)⁻¹ * (ζ ^ (literal j B).toNat + -1) := by
    cases literal j B <;> simp [← sub_eq_add_neg, ne]
  simp only [eq]
  exact h

/-- A table of period `u` is an arbitrary accepting set on the residues.
    The offset from constant wires is absorbed by translating the table. -/
def Gate {A : Type} [Fintype A] (u : ℕ) (x : A → Signal I) (out : Signal I) : Prop :=
  ∃ (w : A → ℕ) (t : ℕ → Bool), (∀ n, t (n+u) = t n) ∧
    ∀ B, out B = t (∑ i, w i * (x i B).toNat)

/-- `S` bounds the number of incoming signals, not their multiplicities.
    A shared circuit of size S can be unfolded this way. Conversely a tree
    has at most 1+S+…+S^d gates; equal children can be shared. -/
inductive Network (I : Type) [DecidableEq I] [Fintype I] (p q b k S : ℕ) : ℕ → Signal I → Prop
  | bottom {out} (gate : Gate (q*p^b) literal out) : Network I p q b k S 0 out
  | keep {d out} (prev : Network I p q b k S d out) : Network I p q b k S (d+1) out
  | layer {d out} {A : Type} [Fintype A] (x : A → Signal I) (small : Fintype.card A ≤ S)
      (prev : ∀ i, Network I p q b k S d (x i)) (gate : Gate (p^k) x out) :
      Network I p q b k S (d+1) out

def exponent (p q b k : ℕ) : ℕ → ℕ
  | 0 => 2 * (q*p^b)
  | d+1 => (exponent p q b k d + 1) * p^k

variable [Fintype I] [Fact p.Prime] [CharP K p]

private theorem exponent_step (p q b k d : ℕ) [Fact p.Prime] :
    exponent p q b k d ≤ exponent p q b k (d+1) := by
  rw [exponent]
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))

/-- Uniform polynomial term bound for each fixed architecture. Repetitions
    are treated as jumps, so no bound on the natural wire weights is used. -/
theorem Network.cost {ζ : K} (root : IsPrimitiveRoot ζ q) (hq : 1 < q)
    {out : Signal I} (net : Network I p q b k S d out) :
    Cost q ((Fintype.card I + S + 2) ^ exponent p q b k d) (fun B => ((out B).toNat : K)) := by
  let M := Fintype.card I + S + 2
  have hM : 0 < M := by unfold M; omega
  induction net with
  | bottom gate =>
    obtain ⟨w, t, per, eq⟩ := gate
    have h := periodic_gate root (by omega) b univ (literal (I := I)) w
      (fun i _ => literal_cost root hq i) (fun a ha i _ => literal_phase i a ha (by omega))
      (fun n => ((t n).toNat : K)) (by simp only [per, forall_const])
    simp only [eq]
    apply h.mono
    rw [exponent, pow_mul _ 2, card_univ, Fintype.card_prod, Fintype.card_bool]
    apply Nat.pow_le_pow_left
    rw [pow_two, Nat.add_mul, Nat.mul_add (Fintype.card I + S)]
    omega
  | @keep d out prev ih =>
    exact ih.mono (Nat.pow_le_pow_right hM (exponent_step p q b k d))
  | @layer d out A inst x small prev gate ih =>
    obtain ⟨w, t, per, eq⟩ := gate
    have h := periodic_gate (IsPrimitiveRoot.one (M := K)) (by decide) k univ x w
      (fun i _ => ih i) (fun a ha i _ => by
        rw [pow_one] at ha
        simpa [ha] using (Cost.const (q := q) (I := I) (1 : K)))
      (fun n => ((t n).toNat : K)) (by simp [per])
    simp only [eq]
    apply h.mono
    rw [exponent, one_mul, pow_mul _ (exponent p q b k d + 1), card_univ,
      pow_succ' _ (exponent p q b k d)]
    apply Nat.pow_le_pow_left
    have size : Fintype.card A + 1 ≤ M := by unfold M; omega
    have one : 1 ≤ M ^ exponent p q b k d := Nat.one_le_pow _ _ hM
    exact (Nat.add_le_add_right one _).trans (by
      rw [Nat.add_comm, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ size)

end SymmetricPeriods
