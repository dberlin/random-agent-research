module

public import SharedSummaries.Basic
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace SharedSummaries
open Finset

/-- The next parity mask can depend on every preceding answer. -/
inductive ParityTree (n : ℕ) where
  | leaf (v : Bit)
  | ask (a : Word n) (zero one : ParityTree n)

namespace ParityTree
variable {n : ℕ}

def depth : ParityTree n → ℕ
  | leaf _ => 0
  | ask _ l r => max l.depth r.depth + 1

def eval (x : Word n) : ParityTree n → Bit
  | leaf v => v
  | ask a l r => if ∑ i, a i * x i = 0 then l.eval x else r.eval x
end ParityTree

/-- A common summary is computed without any cost restriction; only its
range and the depths of the individual output trees are constrained. -/
structure AdaptiveSummary (b r t : ℕ) where
  summary : Word (2*b) → Word r
  tree : Word r → Fin b → ParityTree (2*b)
  bounded : ∀ u i, (tree u i).depth ≤ t

def AdaptiveSummary.predict {b r t : ℕ} (M : AdaptiveSummary b r t) (x : Word (2*b)) : Word b :=
  fun i => (M.tree (M.summary x) i).eval x

namespace ParityTree
variable {b t : ℕ}

/-- Discrepancy controlled uniformly after modulation by any character.
This property can be iterated without Fourier inversion. -/
def Controlled (b : ℕ) (g : ℕ → ℝ) (f : Word (2*b) → ℝ) (C : ℝ) :=
  ∀ a : Word (2*b), |discrepancy b (fun x => chi a x * f x) g| ≤ C

private theorem modulate (a d x : Word (2*b)) : chi (a+d) x = chi a x * chi d x := by
  simp [chi, add_mul, sum_add_distrib, sign_add]

private theorem split_discrepancy (a d : Word (2*b)) (l r : ParityTree (2*b))
    (g : ℕ → ℝ) (f : Word (2*b) → ℝ) :
    discrepancy b (fun x => chi a x * (f x * sign ((ask d l r).eval x))) g =
    (discrepancy b (fun x => chi a x * (f x * sign (l.eval x))) g +
     discrepancy b (fun x => chi (a+d) x * (f x * sign (l.eval x))) g +
     discrepancy b (fun x => chi a x * (f x * sign (r.eval x))) g -
     discrepancy b (fun x => chi (a+d) x * (f x * sign (r.eval x))) g) / 2 := by
  unfold discrepancy
  rw [← add_div, ← add_div, ← sub_div, div_right_comm]
  congr 1
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),sum_mul,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  simp only [modulate,eval]
  by_cases hx : ∑ i, d i*x i = 0
  · have he : chi d x = 1 := by simp [chi,hx,sign]
    rw [he,ite_eq_left hx]; ring
  · have he : chi d x = -1 := by simp [chi,hx,sign]
    rw [he,ite_eq_right hx]; ring

theorem Controlled.tree {g : ℕ → ℝ} {f : Word (2*b) → ℝ} {C : ℝ}
    (hf : Controlled b g f C) (hc : 0 ≤ C) (L : ParityTree (2*b)) (ht : L.depth ≤ t) :
    Controlled b g (fun x => f x * sign (L.eval x)) (C * 2^t) := by
  induction L generalizing t with
  | leaf v =>
    intro a
    have e : discrepancy b (fun x => chi a x * (f x * sign ((leaf v).eval x))) g =
        discrepancy b (fun x => chi a x * f x) g * sign v := by
      unfold discrepancy
      rw [div_mul_eq_mul_div,sum_mul]
      congr 1
      exact sum_congr rfl fun x _ => by simp only [eval]; ring
    rw [e, abs_mul, abs_sign, mul_one]
    exact (hf a).trans (le_mul_of_one_le_right hc (one_le_pow₀ (by norm_num)))
  | ask d l r il ir =>
    cases t with
    | zero => simp [depth] at ht
    | succ t =>
      simp only [depth,Nat.succ_le_succ_iff,max_le_iff] at ht
      intro a
      rw [split_discrepancy,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
        div_le_iff₀ (by norm_num : (0:ℝ) < 2),pow_succ]
      have h₁ := abs_le.mp (il ht.1 a)
      have h₂ := abs_le.mp (il ht.1 (a+d))
      have h₃ := abs_le.mp (ir ht.2 a)
      have h₄ := abs_le.mp (ir ht.2 (a+d))
      rw [abs_le]
      constructor <;> linarith

/-- Every ordered tuple may repeat indices. The induction multiplies the
costs of trees rather than charging for all output coordinates. -/
theorem tuple_discrepancy {C : ℝ} (hc : 0 ≤ C) (g : ℕ → ℝ)
    (hg : ∀ a, |discrepancy b (chi a) g| ≤ C)
    (L : Fin b → ParityTree (2*b)) (ht : ∀ i, (L i).depth ≤ t)
    {k : ℕ} (u : Fin k → Fin b) :
    |discrepancy b (fun x => ∏ i, sign ((L (u i)).eval x)) g| ≤ C * 2^(k*t) := by
  have step (s : Finset (Fin k)) : Controlled b g
      (fun x => ∏ i ∈ s, sign ((L (u i)).eval x)) (C * 2^(s.card*t)) := by
    induction s using Finset.induction_on with
    | empty => intro a; simpa using hg a
    | @insert i s hi ih =>
      have h := ih.tree (by positivity) (L (u i)) (ht _)
      rw [card_insert_of_notMem hi,add_mul,one_mul,pow_add,← mul_assoc]
      simp only [prod_insert hi, mul_comm (sign ((L (u i)).eval _))]
      exact h
  have h := step univ 0
  have e (x : Word (2*b)) : chi 0 x = 1 := by simp [chi,sign]
  simpa [e] using h

#print axioms tuple_discrepancy
end ParityTree
end SharedSummaries
