module

public import AtomWindow

@[expose] public section
namespace Multi.UnorderedGap.Atoms.Schedule
open Exec

def tail (s : ℕ) := Nat.log 2 (window s) / 8
def early (s : ℕ) := Nat.log 64 (window s ^ 2 / (2*Nat.clog 2 (tail s)))
def height (s : ℕ) := early s + tail s
def arity (s : ℕ) := 2 * 2^height s

lemma early_power {s : ℕ} (large : 32 ≤ window s) : 64^early s ≤ window s ^ 2 := by
  unfold early
  by_cases z : window s ^ 2 / (2*Nat.clog 2 (tail s)) = 0
  · rw [z,Nat.log_zero_right,pow_zero]
    exact Nat.one_le_pow _ _ (by omega)
  exact (Nat.pow_log_le_self _ z).trans (Nat.div_le_self _ _)

lemma early_cut {s : ℕ} (big : 0 < window s ^ 2 / (2*Nat.clog 2 (tail s))) (i : ℕ) :
    i ≤ early s ↔ 64^i*(2*Nat.clog 2 (tail s)) ≤ window s ^ 2 := by
  have d : 0 < 2*Nat.clog 2 (tail s) := by
    by_contra! bad
    rw [show 2*Nat.clog 2 (tail s) = 0 by omega,Nat.div_zero] at big
    omega
  rw [early,Nat.le_log_iff_pow_le (by decide : 1 < 64) big.ne',Nat.le_div_iff_mul_le d]

lemma width_limit {s : ℕ} (large : 32 ≤ window s) : 2^height s ≤ window s := by
  have a : 2^(6*early s) ≤ window s ^ 2 := by
    rw [pow_mul]; exact early_power large
  have b : 2^(8*tail s) ≤ window s :=
    (Nat.pow_le_pow_right (by decide) (show 8*tail s ≤ Nat.log 2 (window s) by unfold tail; omega)).trans
      (Nat.pow_log_le_self 2 (by omega))
  by_cases small : height s ≤ 8*tail s
  · exact (Nat.pow_le_pow_right (by decide) small).trans b
  have square : (2^height s)^2 ≤ window s^2 := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (show height s*2 ≤ 6*early s by unfold height at *; omega)).trans a
  nlinarith only [square]

variable {X : Type} {Γ : X → Env} {s : X → ℕ}

lemma window_code (hs : N Γ s) : N Γ (fun x => window (s x)) := ceiling (ceiling hs)
lemma tail_code (hs : N Γ s) : N Γ (fun x => tail (s x)) :=
  ((N.const 2).log (window_code hs)).div (N.const 8)
lemma early_code (hs : N Γ s) : N Γ (fun x => early (s x)) :=
  (N.const 64).log (((window_code hs).pow 2).div ((N.const 2).mul (ceiling (tail_code hs))))
lemma height_code (hs : N Γ s) : N Γ (fun x => height (s x)) := (early_code hs).add (tail_code hs)
lemma arity_code (hs : N Γ s) (large : ∀ x, 32 ≤ window (s x)) : N Γ (fun x => arity (s x)) :=
  (N.const 2).mul (((height_code hs).pow2 (window_code hs)).congr fun x => min_eq_left (width_limit (large x)))

end Multi.UnorderedGap.Atoms.Schedule
