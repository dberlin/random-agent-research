module

public import RecoverCostDet
public import RecoverFit

@[expose] public section

/-!
# Instrumented natural-number routines of the fitting search

Powers by repeated multiplication, the ceiling logarithm by repeated multiplication,
trial division and the prime search. Every operation on natural numbers is charged
`opCost` of its operands, as for rationals.
-/


namespace ThresholdCounting.Recover
open Counted

/-- `b ^ k` by `k` multiplications. -/
def cpowN (b : ℕ) : ℕ → Counted ℕ
  | 0 => pure 1
  | k + 1 => do
    let x ← cpowN b k
    cnat (· * ·) x b

lemma cpowN_val (b : ℕ) : ∀ k, (cpowN b k).val = b ^ k
  | 0 => rfl
  | k + 1 => by simp [cpowN, cpowN_val b k, pow_succ]

lemma cpowN_cost (b : ℕ) {G : ℕ} : ∀ k, b ^ k ≤ 2 ^ G → b ≤ 2 ^ G →
    (cpowN b k).cost ≤ k * (4 * G + 5) ^ 2
  | 0, _, _ => by simp [cpowN]
  | k + 1, hk, hb => by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0
      have ih := cpowN_cost 0 k (by rcases k with _ | k <;> simp [Nat.one_le_two_pow]) hb
      simp only [cpowN, bind_cost, cnat_cost]
      have := opCost_nat_le (a := (cpowN 0 k).val) (b := 0) (G := G)
        (by rw [cpowN_val]; rcases k with _ | k <;> simp [Nat.one_le_two_pow]) hb
      push_cast at this ⊢
      nlinarith
    · have hk' : b ^ k ≤ 2 ^ G := (Nat.pow_le_pow_right h0 (Nat.le_succ k)).trans hk
      have ih := cpowN_cost b k hk' hb
      simp only [cpowN, bind_cost, cnat_cost]
      have := opCost_nat_le (a := (cpowN b k).val) (b := b) (G := G) (by rw [cpowN_val]; exact hk') hb
      nlinarith

/-- The ceiling logarithm by repeated multiplication: the first `k` with `n ≤ b ^ k`. -/
def cclogAux (b n : ℕ) : ℕ → ℕ → ℕ → Counted ℕ
  | 0, k, _ => pure k
  | fuel + 1, k, pw => do
    tick (opCost n pw)
    if n ≤ pw then pure k else do
      let pw' ← cnat (· * ·) pw b
      let k' ← cnat (· + ·) k 1
      cclogAux b n fuel k' pw'

def cclog (b n : ℕ) : Counted ℕ := cclogAux b n n 0 1

lemma cclogAux_val {b n : ℕ} (hb : 1 < b) : ∀ fuel k, k ≤ Nat.clog b n →
    Nat.clog b n ≤ k + fuel → (cclogAux b n fuel k (b ^ k)).val = Nat.clog b n
  | 0, k, h1, h2 => by simp only [cclogAux, pure_val]; omega
  | fuel + 1, k, h1, h2 => by
    simp only [cclogAux, bind_val]
    split
    · next h =>
      have := (Nat.clog_le_iff_le_pow (x := n) (y := k) hb).mpr h
      simp only [pure_val]; omega
    · next h =>
      have hlt : k < Nat.clog b n := (Nat.lt_clog_iff_pow_lt (x := n) (y := k) hb).mpr (by omega)
      simp only [bind_val, cnat_val]
      rw [← pow_succ]
      exact cclogAux_val hb fuel (k + 1) (by omega) (by omega)

lemma clog_le_self {b : ℕ} (hb : 1 < b) (n : ℕ) : Nat.clog b n ≤ n :=
  Nat.clog_le_of_le_pow ((Nat.lt_pow_self hb).le)

lemma cclog_val {b : ℕ} (hb : 1 < b) (n : ℕ) : (cclog b n).val = Nat.clog b n := by
  have := cclogAux_val (n := n) hb n 0 (Nat.zero_le _) (by have := clog_le_self hb n; omega)
  simpa [cclog] using this

lemma cclogAux_cost {b n G : ℕ} (hb : 1 < b) (hG : b * n ≤ 2 ^ G) (hn : 1 ≤ n) (fuel : ℕ) :
    ∀ k, k ≤ Nat.clog b n →
      (cclogAux b n fuel k (b ^ k)).cost ≤ (Nat.clog b n + 1 - k) * (3 * (4 * G + 5) ^ 2) := by
  induction fuel with
  | zero => intro k _; simp [cclogAux]
  | succ fuel ih =>
    intro k h1
    have hpk : b ^ k ≤ b * n := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp only [pow_zero]; exact Nat.mul_le_mul (by omega : 1 ≤ b) hn
      · have h2 : b ^ (k - 1) < n := by
          rcases Nat.lt_or_ge 1 n with hn1 | hn1
          · have := Nat.pow_pred_clog_lt_self b hn1
            rw [Nat.pred_eq_sub_one] at this
            exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) this
          · have : Nat.clog b n = 0 := Nat.clog_of_right_le_one hn1 b
            omega
        calc b ^ k = b * b ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
          _ ≤ b * n := Nat.mul_le_mul_left _ h2.le
    have hnG : n ≤ 2 ^ G := le_trans (Nat.le_mul_of_pos_left n (by omega)) hG
    have hop : opCost (n : ℚ) ((b ^ k : ℕ) : ℚ) ≤ (4 * G + 5) ^ 2 := opCost_nat_le hnG (hpk.trans hG)
    have hQ : 3 * (4 * G + 5) ^ 2 ≤ (Nat.clog b n + 1 - k) * (3 * (4 * G + 5) ^ 2) :=
      Nat.le_mul_of_pos_left _ (by omega)
    simp only [cclogAux, bind_cost, tick_cost]
    split
    · simp only [pure_cost]
      omega
    · next h =>
      have hlt : k < Nat.clog b n := (Nat.lt_clog_iff_pow_lt (x := n) (y := k) hb).mpr (by omega)
      have hop2 : opCost ((b ^ k : ℕ) : ℚ) (b : ℚ) ≤ (4 * G + 5) ^ 2 :=
        opCost_nat_le (hpk.trans hG) (le_trans (Nat.le_mul_of_pos_right b hn) hG)
      have hop3 := opCost_nat_le (h1.trans ((clog_le_self hb n).trans hnG)) Nat.one_le_two_pow
      simp only [bind_cost, cnat_cost, cnat_val]
      rw [← pow_succ]
      have ih := ih (k + 1) (by omega)
      have e1 : Nat.clog b n + 1 - k = (Nat.clog b n + 1 - (k + 1)) + 1 := by omega
      rw [e1, add_mul, one_mul]
      omega

lemma cclog_cost {b n G : ℕ} (hb : 1 < b) (hG : b * n ≤ 2 ^ G) (hn : 1 ≤ n) :
    (cclog b n).cost ≤ (n + 1) * (3 * (4 * G + 5) ^ 2) := by
  have := cclogAux_cost hb hG hn n 0 (Nat.zero_le _)
  have h2 := clog_le_self hb n
  simp only [cclog, pow_zero] at this ⊢
  refine this.trans (Nat.mul_le_mul_right _ (by omega))

/-- Counting a length visits a cell and increments the counter at each step.
Building a range instead stores a cell and makes the same increment. This is
the full construction cost, independent of how early the subsequent scan stops. -/
def counterCost (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, (1 + opCost (k : ℚ) ((1 : ℕ) : ℚ))

abbrev counterB (n G : ℕ) : ℕ := n * (1 + (4 * G + 5) ^ 2)

lemma counterCost_le {n G : ℕ} (hn : n ≤ 2 ^ G) : counterCost n ≤ counterB n G := by
  calc
    counterCost n ≤ ∑ _k ∈ Finset.range n, (1 + (4 * G + 5) ^ 2) :=
      Finset.sum_le_sum fun k hk => Nat.add_le_add_left
        (opCost_nat_le (le_trans (Finset.mem_range.mp hk).le hn) Nat.one_le_two_pow) _
    _ = counterB n G := by simp [counterB]

/-! ### Trial division -/

/-- All items pass a counted test; one cell per visited item. -/
def call {α : Type} (p : α → Counted Bool) : List α → Counted Bool
  | [] => pure true
  | a :: as => do
    tick 1
    let b ← p a
    if b then call p as else pure false

lemma call_val {α : Type} (p : α → Counted Bool) (l : List α) :
    (call p l).val = l.all fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [call, bind_val, List.all_cons]
    cases (p a).val <;> simp [ih]

lemma call_cost {α : Type} (p : α → Counted Bool) (l : List α) {c : ℕ}
    (h : ∀ a ∈ l, (p a).cost ≤ c) : (call p l).cost ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [call]
  | cons a as ih =>
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [call, bind_cost, tick_cost, List.length_cons]
    cases (p a).val
    · simp only [Bool.false_eq_true, ite_false, pure_cost]; nlinarith
    · simp only [ite_true]; nlinarith

/-- Counted trial division. -/
def cisPrimeTD (n : ℕ) : Counted Bool := do
  tick (opCost ((2 : ℕ) : ℚ) (n : ℚ))
  if 2 ≤ n then do
    tick (counterCost n)
    call (fun (d : ℕ) => do
      tick (opCost (d : ℚ) ((2 : ℕ) : ℚ))
      if d < 2 then pure true else do
        tick (opCost (n : ℚ) (d : ℚ) + opCost ((n % d : ℕ) : ℚ) ((0 : ℕ) : ℚ))
        pure (decide (n % d ≠ 0))) (List.range n)
  else pure false

lemma cisPrimeTD_val (n : ℕ) : (cisPrimeTD n).val = isPrimeTD n := by
  simp only [cisPrimeTD, bind_val, isPrimeTD]
  split
  · next h =>
    rw [bind_val, call_val]
    simp only [h, decide_true, Bool.true_and]
    congr 1
    funext d
    simp only [bind_val]
    split
    · next hd => simp [hd]
    · next hd => simp [hd]
  · next h => simp [h]

lemma cisPrimeTD_cost (n : ℕ) {G : ℕ} (hn : n ≤ 2 ^ G) (h2 : 2 ≤ 2 ^ G) :
    (cisPrimeTD n).cost ≤ (n + 1) * (6 * (4 * G + 5) ^ 2) := by
  have hop2 : opCost ((2 : ℕ) : ℚ) (n : ℚ) ≤ (4 * G + 5) ^ 2 := opCost_nat_le h2 hn
  simp only [cisPrimeTD, bind_cost, tick_cost]
  split
  · have := call_cost (fun (d : ℕ) => do
        tick (opCost (d : ℚ) ((2 : ℕ) : ℚ))
        if d < 2 then pure true else do
          tick (opCost (n : ℚ) (d : ℚ) + opCost ((n % d : ℕ) : ℚ) ((0 : ℕ) : ℚ))
          pure (decide (n % d ≠ 0))) (List.range n) (c := 3 * (4 * G + 5) ^ 2) (fun d hd => by
        have hdn : d ≤ 2 ^ G := (List.mem_range.mp hd).le.trans hn
        have h1 : opCost (d : ℚ) ((2 : ℕ) : ℚ) ≤ (4 * G + 5) ^ 2 := opCost_nat_le hdn h2
        have h3 : opCost (n : ℚ) (d : ℚ) ≤ (4 * G + 5) ^ 2 := opCost_nat_le hn hdn
        have h4 : opCost ((n % d : ℕ) : ℚ) ((0 : ℕ) : ℚ) ≤ (4 * G + 5) ^ 2 :=
          opCost_nat_le ((Nat.mod_le _ _).trans hn) (Nat.zero_le _)
        simp only [bind_cost, tick_cost]
        split
        · simp only [pure_cost]; omega
        · simp only [bind_cost, tick_cost, pure_cost]
          omega)
    simp only [List.length_range] at this
    have hq : 1 ≤ (4 * G + 5) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hrange := counterCost_le hn
    unfold counterB at hrange
    simp only [bind_cost, tick_cost]
    nlinarith only [hop2, this, hrange, Nat.mul_le_mul_left n hq, hq]
  · simp only [pure_cost]
    have hq : 1 ≤ (4 * G + 5) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith

/-- The counted prime search: candidates `P, P+1, …, 2P` in order. -/
def cprimeSearch (P : ℕ) : Counted ℕ := do
  let count ← cnat (· + ·) P 1
  tick (counterCost count)
  let r ← cfindSome (fun (k : ℕ) => do
    let x ← cnat (· + ·) P k
    let b ← cisPrimeTD x
    pure (if b then some x else none)) (List.range count)
  pure (r.getD 2)

lemma findSome_ite_eq_find_map {q : ℕ → Bool} {g : ℕ → ℕ} :
    ∀ l : List ℕ, l.findSome? (fun k => if q (g k) then some (g k) else none) = (l.map g).find? q
  | [] => rfl
  | a :: l => by
    simp only [List.findSome?_cons, List.map_cons, List.find?_cons]
    cases q (g a) with
    | true => rfl
    | false => exact findSome_ite_eq_find_map l

lemma cprimeSearch_val (P : ℕ) : (cprimeSearch P).val = primeSearch P := by
  simp only [cprimeSearch, bind_val, pure_val, cnat_val, cfindSome_val, cisPrimeTD_val, primeSearch]
  rw [findSome_ite_eq_find_map]

/-- Range length, range construction, then one addition and trial division per visit. -/
abbrev primeSearchB (P G : ℕ) : ℕ :=
  (4 * G + 5) ^ 2 + counterB (P + 1) G +
    (P + 1) * ((4 * G + 5) ^ 2 + (2 * P + 1) * (6 * (4 * G + 5) ^ 2) + 1)

lemma cprimeSearch_cost (P : ℕ) {G : ℕ} (hP : 2 * P + 2 ≤ 2 ^ G) :
    (cprimeSearch P).cost ≤ primeSearchB P G := by
  have hcount := opCost_nat_le (show P ≤ 2 ^ G by omega) Nat.one_le_two_pow
  have hrange := counterCost_le (show P + 1 ≤ 2 ^ G by omega)
  have := cfindSome_cost (fun (k : ℕ) => do
    let x ← cnat (· + ·) P k
    let b ← cisPrimeTD x
    pure (if b then some x else none)) (List.range (P + 1))
    (c := (4 * G + 5) ^ 2 + (2 * P + 1) * (6 * (4 * G + 5) ^ 2)) (fun k hk => by
      have hk' := List.mem_range.mp hk
      simp only [bind_cost, cnat_cost, cnat_val, pure_cost, add_zero]
      exact Nat.add_le_add (opCost_nat_le (by omega) (by omega))
        ((cisPrimeTD_cost (P + k) (G := G) (by omega) (by omega)).trans
          (Nat.mul_le_mul_right _ (by omega))))
  simp only [List.length_range] at this
  simp only [cprimeSearch, bind_cost, cnat_cost, cnat_val, tick_cost, pure_cost, add_zero, primeSearchB]
  omega

end ThresholdCounting.Recover
