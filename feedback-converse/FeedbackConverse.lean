module

public import Population
public import Potential
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace Feedback
open Finset

variable {X : Type} {S : Finset X} {F : X → Strategy} {h e L : ℕ}

/-- One output prefix suffices. All messages in a fixed bucket can be
continued with the same remaining error budget, even with full feedback. -/
theorem block_bound (code : Decodes S F h e L) {b : ℕ} (bh : b ≤ h) (be : b ≤ e)
    {a : ℚ} (hi : a ≤ 1) {C : ℚ}
    (next : ∀ (T : Finset X) (G : X → Strategy) (j : ℕ), j ≤ b →
      Decodes T G (h-b) (e-j) L → (2-a)^b * a^j * (T.card : ℚ) ≤ C) :
    (S.card : ℚ) ≤ ((b:ℚ)+1) * C := by
  obtain ⟨w, hw, hm⟩ := heavy S F b a hi
  rw [partition_mass, hw, mul_sum] at hm
  refine hm.trans ?_
  calc
    _ ≤ ∑ _j ∈ range (b+1), C := by
      refine sum_le_sum ?_
      intro j hj
      have jb := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [← mul_assoc]
      exact next _ _ j jb (residual S F code w hw bh (jb.trans be))
    _ = _ := by simp [nsmul_eq_mul]

private theorem final_block (code : Decodes S F h e L) (b k : ℕ) (stop : h ≤ e ∨ e < b) :
    (S.card : ℚ) ≤ ((b:ℚ)+1)^k * potential b h e * L := by
  have scale : (1:ℚ) ≤ ((b:ℚ)+1)^k := one_le_pow₀ (by simp)
  have hp := one_le_potential b h e
  rcases stop with he | he
  · have sat : (S.card : ℚ) ≤ L := by exact_mod_cast saturation S F code he
    exact sat.trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le scale hp))
  · refine (noiseless_bound S F code).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (terminal_cost b h e he.le).trans (le_mul_of_one_le_left (by linarith) scale)

theorem list_bound (b k : ℕ) (size : h < (k+1)*b) (code : Decodes S F h e L) :
    (S.card : ℚ) ≤ ((b:ℚ)+1)^k * potential b h e * L := by
  induction k generalizing S F h e with
  | zero =>
    rw [zero_add, one_mul] at size
    exact final_block code b 0 (by omega)
  | succ k ih =>
    by_cases stop : h ≤ e ∨ e < b
    · exact final_block code b (k+1) stop
    have bh : b ≤ h := by omega
    have be : b ≤ e := by omega
    have eh : e < h := by omega
    have small : h-b < (k+1)*b := by rw [Nat.add_mul, one_mul] at size; omega
    let a : ℚ := 2 * e / ((h:ℚ)+e)
    have lt : (e:ℚ) < h := by exact_mod_cast eh
    have pos : 0 < (h:ℚ)+e := by linarith [show (0:ℚ) ≤ e by positivity]
    have lo : 0 ≤ a := by unfold a; positivity
    have hi : a ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
    have price : a * ((h:ℚ)+e) = 2 * e := div_mul_cancel₀ _ pos.ne'
    rw [pow_succ', mul_assoc ((b:ℚ)+1) _ (potential b h e), mul_assoc ((b:ℚ)+1) _ (L:ℚ)]
    refine block_bound code bh be hi ?_
    intro T G j jb cont
    have p := block_price bh (jb.trans be) jb lo hi price
    have ht : 0 ≤ 2-a := by linarith
    calc
      _ ≤ (2-a)^b * a^j * (((b:ℚ)+1)^k * potential b (h-b) (e-j) * L) :=
        mul_le_mul_of_nonneg_left (ih small cont) (by positivity)
      _ = ((b:ℚ)+1)^k * ((2-a)^b * a^j * potential b (h-b) (e-j)) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p (by positivity)) (by positivity)

/-- Finite, uniform in the number of errors and the output list bound. -/
theorem converse (b : ℕ) (hb : 0 < b) (code : Decodes S F h e L) :
    (S.card : ℚ) ≤ ((b:ℚ)+1)^(h/b) * potential b h e * L := by
  apply list_bound b (h/b) _ code
  exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)

/-- Moving towards the mean from below does not decrease a binomial term.
No division by a probability: the degenerate cases are included. -/
private lemma rising {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {n r : ℕ} (rn : r ≤ n) (bal : x * ↑(n-r) = y * r)
    (i : ℕ) (ir : i ≤ r) :
    x^i * y^(n-i) * n.choose i ≤ x^r * y^(n-r) * n.choose r := by
  let term (k : ℕ) : ℚ := x^k * y^(n-k) * n.choose k
  suffices chain : ∀ k, i ≤ k → k ≤ r → term i ≤ term k from chain r ir le_rfl
  intro k ik
  induction k, ik using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j _ ih =>
    intro jr
    refine (ih (by omega)).trans ?_
    have cmp : y * (j+1:ℚ) ≤ x * ↑(n-j) := by
      calc
        _ ≤ y * r := mul_le_mul_of_nonneg_left (by exact_mod_cast jr) hy
        _ = _ := bal.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast (show n-r ≤ n-j by omega)) hx
    have adj : (n.choose (j+1) : ℚ) * (j+1:ℚ) = (n.choose j : ℚ) * ↑(n-j) := by
      exact_mod_cast Nat.choose_succ_right_eq n j
    apply le_of_mul_le_mul_right _ (show (0:ℚ) < j+1 by positivity)
    unfold term
    rw [show n-j = n-(j+1)+1 by omega, pow_succ y, pow_succ x,
      mul_assoc _ (n.choose (j+1) : ℚ), adj]
    have t := mul_le_mul_of_nonneg_left cmp
      (show 0 ≤ x^j * y^(n-(j+1)) * n.choose j by positivity)
    linarith only [t]

theorem mode_bound {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (bal : x * e = y * h) :
    (x+y)^(h+e) ≤ ((h:ℚ)+e+1) * (x^h * y^e * (h+e).choose h) := by
  rw [add_pow]
  calc
    _ ≤ ∑ _i ∈ range (h+e+1), x^h * y^e * (h+e).choose h := by
      refine sum_le_sum ?_
      intro i hi
      have il := Nat.le_of_lt_succ (mem_range.mp hi)
      rcases le_total i h with ih | ih
      · simpa only [Nat.add_sub_cancel_left] using
          rising hx hy (Nat.le_add_right h e) (by simpa using bal) i ih
      · have t := rising hy hx (Nat.le_add_left e h) (by simpa using bal.symm)
          (h+e-i) (by omega)
        rw [Nat.sub_sub_self il, Nat.add_sub_cancel, Nat.choose_symm il,
          ← Nat.choose_symm_add (a := h) (b := e), mul_comm (y^_), mul_comm (y^e)] at t
        exact t
    _ = _ := by simp [nsmul_eq_mul]

/-- The leading factor is exactly the threshold-search power bound. -/
theorem rate_converse (b : ℕ) (hb : 0 < b) (code : Decodes S F h e L)
    {a : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1) (price : a * ((h:ℚ)+e) = 2 * e) :
    (S.card : ℚ) ≤ ((b:ℚ)+1)^(h/b) *
      (((h:ℚ)+e+1) * (2-a)^h * a^e * ((h:ℚ)+1)^b * ((e:ℚ)+1)^b) * L := by
  refine (converse b hb code).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
  rw [potential, div_le_iff₀ (denom_pos h e)]
  have t := mode_bound (h := h) (e := e) (show 0 ≤ 2-a by linarith) ha (by linarith)
  rw [sub_add_cancel] at t
  have u := mul_le_mul_of_nonneg_right t (show 0 ≤ ((h:ℚ)+1)^b * ((e:ℚ)+1)^b by positivity)
  linarith only [u]

#print axioms block_bound
#print axioms converse
#print axioms rate_converse
end Feedback
