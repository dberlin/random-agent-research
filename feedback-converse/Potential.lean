module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Feedback

/-- The two polynomial factors pay for holding the channel parameter fixed
through a whole block, including when the remaining budget is small. -/
def potential (b h e : ℕ) : ℚ :=
  2^(h+e) * ((h:ℚ)+1)^b * ((e:ℚ)+1)^b / ((h+e).choose h : ℚ)

lemma denom_pos (h e : ℕ) : 0 < ((h+e).choose h : ℚ) := by
  exact_mod_cast Nat.choose_pos (Nat.le_add_right h e)

lemma potential_symm (b h e : ℕ) : potential b h e = potential b e h := by
  unfold potential
  rw [Nat.add_comm e h, Nat.choose_symm_add (a := h) (b := e)]
  ring

lemma one_le_potential (b h e : ℕ) : 1 ≤ potential b h e := by
  rw [potential, le_div_iff₀ (denom_pos h e), one_mul]
  have hc : ((h+e).choose h : ℚ) ≤ 2^(h+e) := by exact_mod_cast Nat.choose_le_two_pow (h+e) h
  exact hc.trans ((le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by simp : (1:ℚ) ≤ h+1) (n := b))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))))

lemma terminal_cost (b h e : ℕ) (he : e ≤ b) : (2:ℚ)^h ≤ potential b h e := by
  rw [potential, le_div_iff₀ (denom_pos h e), Nat.choose_symm_add (a := h) (b := e)]
  have hc : ((h+e).choose e : ℚ) ≤ ((h:ℚ)+1)^b := by
    exact_mod_cast (Nat.choose_add_le_add_one_pow h e).trans
      (Nat.pow_le_pow_right (Nat.succ_pos h) he)
  have ht : (2:ℚ)^h ≤ 2^(h+e) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right h e)
  exact (mul_le_mul ht hc (by positivity) (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))

private lemma cushion (x : ℚ) (hx : 0 ≤ x) (b : ℕ) :
    (x + b) * x^b ≤ x * (x+1)^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.cast_succ, pow_succ, pow_succ]
    have t := mul_le_mul_of_nonneg_right ih (show 0 ≤ x+1 by linarith)
    have p : 0 ≤ (b:ℚ) * x^b := by positivity
    linarith only [t, p]

/-- One unit of time or budget, with a price quoted at block start. -/
lemma step {b n m : ℕ} {x : ℚ}
    (cost : x * ((n:ℚ)+m+1) ≤ 2 * (n+1+(b:ℚ))) :
    x * potential b n m ≤ potential b (n+1) m := by
  have choose : ((n+1+m).choose (n+1) : ℚ) * (n+1:ℚ) =
      ((n:ℚ)+m+1) * ((n+m).choose n : ℚ) := by
    rw [Nat.add_right_comm n 1 m]
    exact_mod_cast (Nat.add_one_mul_choose_eq (n+m) n).symm
  have core : (x * ((n:ℚ)+m+1)) * ((n:ℚ)+1)^b ≤
      2 * ((n:ℚ)+1) * ((n:ℚ)+1+1)^b := by
    have t := mul_le_mul_of_nonneg_right cost (show 0 ≤ ((n:ℚ)+1)^b by positivity)
    linarith only [t, cushion ((n:ℚ)+1) (by positivity) b]
  unfold potential
  rw [← mul_div_assoc, div_le_div_iff₀ (denom_pos n m) (denom_pos (n+1) m)]
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℚ)+1 by positivity)
  rw [mul_assoc _ ((n+1+m).choose (n+1) : ℚ), choose]
  rw [Nat.add_right_comm n 1 m, pow_succ, Nat.cast_succ]
  have h := mul_le_mul_of_nonneg_right core
    (show 0 ≤ (2:ℚ)^(n+m) * ((m:ℚ)+1)^b * ((n+m).choose n : ℚ) by positivity)
  linarith only [h]

lemma advance (b n m d : ℕ) (x : ℚ) (hx : 0 ≤ x) (hd : d ≤ b)
    (cost : x * ((n:ℚ)+d+m) ≤ 2 * ((n:ℚ)+d)) :
    x^d * potential b n m ≤ potential b (n+d) m := by
  suffices aux : ∀ i : ℕ, i ≤ d → x^i * potential b n m ≤ potential b (n+i) m from aux d le_rfl
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (by omega)) hx).trans (step ?_)
    push_cast
    have di : (i:ℚ)+1 ≤ d := by exact_mod_cast hi
    have db : (d:ℚ) ≤ b := by exact_mod_cast hd
    have iz : (0:ℚ) ≤ i := by positivity
    linarith only [cost, db, iz, mul_le_mul_of_nonneg_left di hx]

theorem block_price {h e b j : ℕ} {a : ℚ} (bh : b ≤ h) (je : j ≤ e) (jb : j ≤ b)
    (lo : 0 ≤ a) (hi : a ≤ 1) (quote : a * ((h:ℚ)+e) = 2 * e) :
    (2-a)^b * a^j * potential b (h-b) (e-j) ≤ potential b h e := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le bh
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le je
  rw [Nat.add_comm] at hn hm
  subst h e
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, mul_assoc, potential_symm b n m]
  push_cast at quote
  have ht : 0 ≤ 2-a := by linarith
  have bp : 0 ≤ (b:ℚ) := by positivity
  have c₁ : a * ((m:ℚ)+j+n) ≤ 2 * ((m:ℚ)+j) := by
    linarith only [quote, mul_nonneg lo bp]
  have c₂ : (2-a) * ((n:ℚ)+b+↑(m+j)) ≤ 2 * ((n:ℚ)+b) := by
    push_cast; linarith only [quote]
  refine (mul_le_mul_of_nonneg_left (advance b m n j a lo jb c₁) (pow_nonneg ht b)).trans ?_
  rw [potential_symm b (m+j) n]
  exact advance b n (m+j) b (2-a) ht le_rfl c₂

#print axioms terminal_cost
#print axioms block_price
end Feedback
