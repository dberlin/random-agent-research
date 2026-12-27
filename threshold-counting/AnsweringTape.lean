module

public import AnsweringTapePrinter

@[expose] public section

namespace ThresholdCounting.AnsweringTape
open Finset Families

variable {n C v q p d : ℕ}

/-- Defined as the same maxima as in the family clock. -/
def maxL (P : Printer n C v q) (c : Caps v p) (d : ℕ) :=
  univ.sup fun i => (slot P c d i).length p

def maxB (P : Printer n C v q) (c : Caps v p) (d : ℕ) :=
  univ.sup fun i => (slot P c d i).width

theorem max_caps (P : Printer n C v q) (c : Caps v p) (d : ℕ) :
    maxL P c d ≤ c.L ∧ maxB P c d ≤ c.B :=
  ⟨Finset.sup_le fun i _ => (slot_caps P c d i).1,
    Finset.sup_le fun i _ => (slot_caps P c d i).2⟩

theorem patterns_bound (P : Printer n C v q) (c : Caps v p) (d : ℕ) :
    patterns (K P c d) ≤ maxB P c d := by
  refine Finset.sup_le fun i _ => ?_
  have h := (panel_parameters (slot P c d i).widths).1
  rw [Fintype.card_fun, Fintype.card_bool] at h
  exact h.trans (le_sup (f := fun j => (slot P c d j).width) (mem_univ i))

lemma reciprocal (p : ℕ) : ⌈1 / eps p⌉₊ = 2 ^ p := by
  have h : 1 / eps p = ((2 ^ p : ℕ) : ℚ) := by simp [eps]
  rw [h, Nat.ceil_natCast]

lemma length_bound (P : Printer n C v q) (c : Caps v p) (d : ℕ) :
    m P c d ≤ 8 * (c.B + Fintype.card (Index n C)) * (2 ^ p) ^ 2 := by
  have h := (patterns_bound P c d).trans (max_caps P c d).2
  have hc : Nat.clog 2 (Fintype.card (Index n C)) ≤ Fintype.card (Index n C) :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold m listLength
  rw [Nat.ceil_le]
  push_cast
  rw [div_eq_mul_inv, ← inv_pow, show (eps p)⁻¹ = (2 : ℚ)^p by simp [eps]]
  gcongr

lemma add_budget {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) :
    x + y ≤ 2 ^ (a+b+1) := by
  have h₁ := hx.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right a b))
  have h₂ := hy.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left b a))
  rw [pow_succ]
  omega

lemma mul_budget {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) :
    x * y ≤ 2 ^ (a+b) := by rw [pow_add]; exact Nat.mul_le_mul hx hy

lemma pow_budget {x a : ℕ} (hx : x ≤ 2 ^ a) (b : ℕ) :
    x ^ b ≤ 2 ^ (a*b) := by rw [pow_mul]; exact Nat.pow_le_pow_left hx _

def logs (n B p : ℕ) := Nat.clog 2 n + Nat.clog 2 B + p

/-- Pointwise version of the paper's schedule; all constants are independent
of the input length, scope, precision and width cap. -/
structure Schedule (n q d R : ℕ) (c : Caps v p) : Prop where
  large : 2 ≤ n
  poly : c.L ≤ n ^ q
  rate : 2 ^ d * logs n c.B p ≤ R * n

theorem solver_budget (P : Printer n C v q) (c : Caps v p) {R : ℕ}
    (s : Schedule n q d R c) (a b : ℕ) :
    (Fintype.card (Index n C) + 1) ^ a *
      (maxL P c d + maxB P c d + ⌈1 / eps p⌉₊) ^ (b * 2 ^ d) ≤
    2 ^ (((2+2*C)*a + (q+3)*b*R) * n) := by
  have hn := s.large
  have hH : Fintype.card (Index n C) + 1 ≤ 2 ^ ((2+2*C)*n) := by
    refine (add_budget (index_bound n C) (show 1 ≤ 2 ^ 0 by decide)).trans ?_
    apply Nat.pow_le_pow_right (by decide)
    rw [add_mul, add_mul]
    omega
  have hlog : 1 ≤ Nat.clog 2 n := by
    have h := Nat.le_pow_clog (by decide : 1 < 2) n
    by_contra! he
    rw [show Nat.clog 2 n = 0 by omega] at h
    simp at h
    omega
  obtain ⟨hl, hw⟩ := max_caps P c d
  have hL := (hl.trans s.poly).trans (pow_budget (Nat.le_pow_clog (by decide : 1 < 2) n) q)
  have hB := hw.trans (Nat.le_pow_clog (by decide : 1 < 2) c.B)
  have hY : maxL P c d + maxB P c d + ⌈1 / eps p⌉₊ ≤ 2 ^ ((q+3)*logs n c.B p) := by
    rw [reciprocal]
    refine (add_budget (add_budget hL hB) le_rfl).trans ?_
    apply Nat.pow_le_pow_right (by decide)
    unfold logs
    nlinarith
  refine (mul_budget (pow_budget hH a) (pow_budget hY (b*2^d))).trans ?_
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = (2+2*C)*a*n + (q+3)*b*(2^d * logs n c.B p) := by ring
    _ ≤ (2+2*C)*a*n + (q+3)*b*(R*n) := Nat.add_le_add_left (Nat.mul_le_mul_left _ s.rate) _
    _ = _ := by ring

/-- Costed external trial; clocks for the printer and verifier are the
polynomial-time hypotheses of the application. -/
structure Verifier (n v q : ℕ) where
  run : Bits n → Bits v → Bool
  time : Bits n → Bits v → ℕ
  poly : ∀ x y, time x y ≤ n ^ q

def verification (P : Printer n C v q) (c : Caps v p) (d : ℕ) (V : Verifier n v q) :=
  ∑ x, ∑ j, V.time x (tapes P c d j)

/-- Charge any fixed polynomial in the common and printed lengths for
enumeration and validation, also on unsuccessful slots. -/
def preparation (P : Printer n C v q) (p u : ℕ) :=
  ∑ i, (P.time i + (Record.common v p + ((P.run i).map Record.payload).getD 0) ^ u)

lemma tape_bits (c : Caps v p) {R : ℕ} (s : Schedule n q d R c) : v ≤ n ^ q := by
  have h := c.base.trans s.poly
  unfold Record.common ord at h
  simp only [List.length_finRange] at h
  omega

theorem prep_bound (P : Printer n C v q) (c : Caps v p) {R : ℕ}
    (s : Schedule n q d R c) (u : ℕ) :
    preparation P p u ≤ 2 ^ ((1 + 2*C + q + (2*q+1)*u + 1)*n) := by
  have h := c.base.trans s.poly
  have hpoly : n ^ q ≤ 2 ^ (n*q) := pow_budget Nat.lt_two_pow_self.le _
  have hsum : preparation P p u ≤ Fintype.card (Index n C) * (n^q + (n^q+n^q)^u) := by
    rw [← card_univ, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun i _ => Nat.add_le_add (P.poly i) (Nat.pow_le_pow_left
      (Nat.add_le_add h ?_) _)
    cases e : P.run i with
    | none => exact Nat.zero_le _
    | some r => exact P.size i r e
  refine hsum.trans ((mul_budget (index_bound n C)
    (add_budget hpoly (pow_budget (add_budget hpoly hpoly) u))).trans ?_)
  apply Nat.pow_le_pow_right (by decide)
  have hn := s.large
  nlinarith [Nat.mul_le_mul_right u hn]

theorem verify_bound (P : Printer n C v q) (c : Caps v p) {R : ℕ}
    (s : Schedule n q d R c) (V : Verifier n v q) :
    verification P c d V ≤ 2 ^ ((6 + 2*C + 3*R + q)*n) := by
  have hsum : verification P c d V ≤ 2^n * (m P c d * n^q) := by
    calc
      _ ≤ ∑ _x : Bits n, ∑ _j : Fin (m P c d), n^q :=
        sum_le_sum fun x _ => sum_le_sum fun j _ => V.poly x (tapes P c d j)
      _ = _ := by simp [Bits]
  have hlog : logs n c.B p ≤ R*n :=
    (Nat.le_mul_of_pos_left _ (show 0 < 2^d by positivity)).trans s.rate
  unfold logs at hlog
  have hB : c.B ≤ 2^(R*n) :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hp : 2^p ≤ 2^(R*n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := (length_bound P c d).trans (mul_budget
    (mul_budget (show 8 ≤ 2^3 by decide) (add_budget hB (index_bound n C))) (pow_budget hp 2))
  have hpoly : n ^ q ≤ 2 ^ (n*q) := pow_budget Nat.lt_two_pow_self.le _
  refine hsum.trans ((mul_budget le_rfl (mul_budget hm hpoly)).trans ?_)
  apply Nat.pow_le_pow_right (by decide)
  have hn := s.large
  nlinarith

/-- Substitute the family clock exponents for `a,b`. The estimate charges
printing, capped construction and testing every tape on every input. -/
theorem exponential (P : Printer n C v q) (c : Caps v p) {R : ℕ}
    (s : Schedule n q d R c) (V : Verifier n v q) (u a b : ℕ) :
    preparation P p u +
      (Fintype.card (Index n C) + 1) ^ a *
        (maxL P c d + maxB P c d + ⌈1 / eps p⌉₊) ^ (b * 2 ^ d) +
      verification P c d V ≤
    2 ^ ((1 + 2*C + q + (2*q+1)*u + 1 + ((2+2*C)*a + (q+3)*b*R) +
      (6 + 2*C + 3*R + q) + 2)*n) := by
  refine (add_budget (add_budget (prep_bound P c s u) (solver_budget P c s a b))
    (verify_bound P c s V)).trans ?_
  apply Nat.pow_le_pow_right (by decide)
  have hn := s.large
  nlinarith

#print axioms log_count
#print axioms rejected
#print axioms length_bound
#print axioms max_caps
#print axioms tape_bits
#print axioms solver_budget
#print axioms exponential

end ThresholdCounting.AnsweringTape
