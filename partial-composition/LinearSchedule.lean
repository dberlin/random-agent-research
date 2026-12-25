module
public import LinearStageBudget
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset

def labels (N : ℕ) := Nat.clog 2 (N^8)
def bits (N : ℕ) := Nat.clog 2 (128 * labels N)
def budget (N : ℕ) := Nat.log 2 N - 67
def depth (N : ℕ) := Nat.log 2 (Nat.log 2 N)

private theorem fit {n : ℕ} (hn : 16 ≤ n) :
    (1+4*(n+1))*(n+15)+67 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; nlinarith

theorem bits_bound (N : ℕ) : bits N ≤ depth N + 11 := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have u := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 N)
  have m : labels N ≤ 2^(depth N + 1)*8 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact Nat.pow_le_pow_left (h.le.trans (Nat.pow_le_pow_right (by decide) u)) _
  apply Nat.clog_le_of_le_pow
  rw [pow_succ] at m
  rw [pow_add]
  norm_num
  omega

/-- The actual ceiling choices fit the minimum at the logarithmic trial length. -/
theorem schedule {N : ℕ} (large : 16 ≤ depth N) :
    ∃ l : List ℕ, 0 < l.length ∧ l.length ≤ 1 + 4*(depth N + 1) ∧
      l.head? = some 4 ∧ (∀ t ∈ l, 4 ≤ t) ∧ l.IsChain (fun t u => 2*u+1 ≤ 3*t) ∧
      l.length * bits N + l.sum = budget N ∧
      ∀ h : ℕ, 0 < h → h < l.length → h*bits N + ∑ j ∈ range h, stageMax j < budget N := by
  apply stageBudget_log
  · exact (Nat.sub_le _ _).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have nz : Nat.log 2 N ≠ 0 := by
    intro h
    simp [depth, h] at large
  have capacity := (fit large).trans (Nat.pow_log_le_self 2 nz)
  have bound := Nat.mul_le_mul_left (1+4*(depth N+1))
    (show bits N + 4 ≤ depth N + 15 by have := bits_bound N; omega)
  unfold budget
  omega

theorem scale {N : ℕ} (large : 16 ≤ depth N) :
    2^51 * 2^bits N ≤ N ∧ 2^67 * 2^budget N ≤ N ∧ N < 2^68 * 2^budget N := by
  have nz : N ≠ 0 := by intro h; simp [depth, h] at large
  have l := Nat.log_le_self 2 (Nat.log 2 N)
  change depth N ≤ _ at l
  have ln : Nat.log 2 N ≠ 0 := by omega
  have cap := (fit large).trans (Nat.pow_log_le_self 2 ln)
  have need : depth N + 67 ≤ Nat.log 2 N := by
    have := Nat.mul_le_mul_right (depth N + 15) (show 1 ≤ 1+4*(depth N+1) by omega)
    omega
  have := bits_bound N
  unfold budget
  rw [← pow_add, ← pow_add, ← pow_add]
  refine ⟨(Nat.pow_le_pow_right (by decide) (by omega : 51 + bits N ≤ Nat.log 2 N)).trans
    (Nat.pow_log_le_self 2 nz), ?_, ?_⟩
  · exact Nat.pow_le_of_le_log nz (by omega)
  · exact Nat.lt_pow_of_log_lt (by decide) (by omega)

/-- The schedule is stored last stage first. The tail describes the old list. -/
def alphabet (t : ℕ) := 2^(2*(t+12))
def degree (a : ℕ) (l : List ℕ) := 2^(l.length*a + l.sum)
def weight (a : ℕ) : List ℕ → ℕ
  | [] => 1
  | t :: l => 8 * alphabet t * degree a (t :: l)

theorem degree_cons (a t : ℕ) (l : List ℕ) :
    degree a (t :: l) = 2^a * 2^t * degree a l := by
  simp only [degree, List.length_cons, List.sum_cons, ← pow_add]
  congr 1; ring

theorem weight_step {t a : ℕ} {l : List ℕ}
    (chain : (t :: l).IsChain (fun t u => 2*u+1 ≤ 3*t)) :
    2^a * weight a l ≤ 4 * alphabet t * degree a (t :: l) := by
  rw [degree_cons]
  have bound : weight a l ≤ 4 * alphabet t * 2^t * degree a l := by
    cases l with
    | nil => change 1 ≤ _; unfold alphabet degree; exact Nat.succ_le_of_lt (by positivity)
    | cons u l =>
      have h := (List.isChain_cons_cons.mp chain).1
      apply Nat.mul_le_mul_right
      unfold alphabet
      rw [show (8:ℕ) = 2^3 by decide, show (4:ℕ) = 2^2 by decide,
        ← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.mul_le_mul_left (2^a) bound).trans_eq (by ring)

theorem correction_budget {t a : ℕ} {l : List ℕ}
    (chain : (t :: l).IsChain (fun t u => 2*u+1 ≤ 3*t)) :
    2^a * weight a l + 4 * degree a (t :: l) * alphabet t ≤ weight a (t :: l) := by
  rw [weight, mul_right_comm 4]
  have := weight_step (a:=a) chain
  rw [show 8 * alphabet t * degree a (t :: l) = 2 * (4 * alphabet t * degree a (t :: l)) by ring]
  omega

/-- After the last step, the list fits in half the input and the degree
    parameter strictly exceeds the claimed linear fraction, before padding. -/
theorem final_bounds {N : ℕ} (large : 16 ≤ depth N) {l : List ℕ}
    (chain : (4 :: l).IsChain (fun t u => 2*u+1 ≤ 3*t))
    (total : (4 :: l).length * bits N + (4 :: l).sum = budget N) :
    2 * (2^bits N * alphabet 4 * weight (bits N) l) ≤ N ∧
      N < 2^68 * degree (bits N) (4 :: l) := by
  obtain ⟨_, lo, hi⟩ := scale large
  have d : degree (bits N) (4 :: l) = 2^budget N := by rw [degree, total]
  rw [d]
  refine ⟨?_, hi⟩
  have h := weight_step (a:=bits N) chain
  rw [d] at h
  calc
    _ = 2 * alphabet 4 * (2^bits N * weight (bits N) l) := by ring
    _ ≤ 2 * alphabet 4 * (4 * alphabet 4 * 2^budget N) := Nat.mul_le_mul_left _ h
    _ = 2^67 * 2^budget N := by unfold alphabet; ring
    _ ≤ N := lo

#check schedule
#print axioms schedule
#check scale
#print axioms scale
#check correction_budget
#print axioms correction_budget
#check final_bounds
#print axioms final_bounds
end PartialComposition.Secret.Linear
