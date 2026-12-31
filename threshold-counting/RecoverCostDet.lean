module

public import ClockList
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.InformationTheory.Hamming

@[expose] public section

/-!
# Instrumented building blocks for the recovery clock

Counted combinators used by the instrumented twin of the recovery algorithm (Theorem 8):

* `cvec`, `cmat`: evaluate every entry twin once and store the result (one cell per entry);
* `cisZero`: one comparison with zero;
* `cnat`: one arithmetic operation on natural numbers, charged as on rationals;
* `cget`: a lookup in a stored list, charged its length;
* `cfindSome`, `ccount`: scans, one cell per visited item;
* `cdet`: the determinant by Laplace expansion along the first row. Each entry read is
  charged `rd`, the size of the stored table it is read from.

Every twin comes with its value lemma and a cost bound; `cdet` also with a size bound.
-/


namespace ThresholdCounting.Recover
open Counted Finset Matrix

/-! ### Stored tables -/

/-- Evaluate every entry once and store it; one cell per entry. -/
def cvec {α : Type} {a : ℕ} (e : Fin a → Counted α) : Counted (Fin a → α) :=
  ⟨fun i => (e i).val, ∑ i, ((e i).cost + 1)⟩

@[simp] lemma cvec_val {α : Type} {a : ℕ} (e : Fin a → Counted α) :
    (cvec e).val = fun i => (e i).val := rfl

lemma cvec_cost {α : Type} {a : ℕ} (e : Fin a → Counted α) {c : ℕ} (h : ∀ i, (e i).cost ≤ c) :
    (cvec e).cost ≤ a * (c + 1) := by
  calc (cvec e).cost = ∑ i, ((e i).cost + 1) := rfl
    _ ≤ ∑ _i : Fin a, (c + 1) := sum_le_sum fun i _ => Nat.add_le_add_right (h i) 1
    _ = a * (c + 1) := by simp

/-- A stored matrix: every entry evaluated once. -/
def cmat {α : Type} {a b : ℕ} (e : Fin a → Fin b → Counted α) : Counted (Fin a → Fin b → α) :=
  cvec fun i => cvec (e i)

@[simp] lemma cmat_val {α : Type} {a b : ℕ} (e : Fin a → Fin b → Counted α) :
    (cmat e).val = fun i j => (e i j).val := rfl

lemma cmat_cost {α : Type} {a b : ℕ} (e : Fin a → Fin b → Counted α) {c : ℕ}
    (h : ∀ i j, (e i j).cost ≤ c) : (cmat e).cost ≤ a * (b * (c + 1) + 1) :=
  cvec_cost _ fun i => cvec_cost _ (h i)

/-! ### Single operations -/

/-- A comparison with zero. -/
def cisZero (x : ℚ) : Counted Bool := ⟨decide (x = 0), opCost x 0⟩

@[simp] lemma cisZero_val (x : ℚ) : (cisZero x).val = decide (x = 0) := rfl
@[simp] lemma cisZero_cost (x : ℚ) : (cisZero x).cost = opCost x 0 := rfl

/-- One arithmetic operation (sum, difference, product, quotient with remainder) on natural
numbers, charged as the same operation on rationals. -/
def cnat (f : ℕ → ℕ → ℕ) (a b : ℕ) : Counted ℕ := ⟨f a b, opCost a b⟩

@[simp] lemma cnat_val (f : ℕ → ℕ → ℕ) (a b : ℕ) : (cnat f a b).val = f a b := rfl
@[simp] lemma cnat_cost (f : ℕ → ℕ → ℕ) (a b : ℕ) : (cnat f a b).cost = opCost a b := rfl

/-- A lookup in a stored list, charged its length. -/
def cget {α : Type} (l : List α) (k : Fin l.length) : Counted α := ⟨l.get k, l.length⟩

@[simp] lemma cget_val {α : Type} (l : List α) (k : Fin l.length) : (cget l k).val = l.get k := rfl
@[simp] lemma cget_cost {α : Type} (l : List α) (k : Fin l.length) : (cget l k).cost = l.length := rfl

/-- The binary length of a natural number bounds its operation charge. -/
lemma opCost_nat_le {a b G : ℕ} (ha : a ≤ 2 ^ G) (hb : b ≤ 2 ^ G) :
    opCost a b ≤ (4 * G + 5) ^ 2 :=
  opCost_le' (Fits.nat ha) (Fits.nat hb) le_rfl le_rfl

/-! ### Scans -/

/-- First successful item; one cell per visited item. -/
def cfindSome {α β : Type} (f : α → Counted (Option β)) : List α → Counted (Option β)
  | [] => pure none
  | a :: as => do
    tick 1
    let r ← f a
    match r with
    | some b => pure (some b)
    | none => cfindSome f as

lemma cfindSome_val {α β : Type} (f : α → Counted (Option β)) (l : List α) :
    (cfindSome f l).val = l.findSome? fun a => (f a).val := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [cfindSome, bind_val, List.findSome?_cons]
    cases (f a).val with
    | some b => rfl
    | none => exact ih

lemma cfindSome_cost {α β : Type} (f : α → Counted (Option β)) (l : List α) {c : ℕ}
    (h : ∀ a ∈ l, (f a).cost ≤ c) : (cfindSome f l).cost ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [cfindSome]
  | cons a as ih =>
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [cfindSome, bind_cost, tick_cost, List.length_cons]
    cases (f a).val with
    | some b => simp only [pure_cost]; nlinarith
    | none => simp only; nlinarith

/-- Count the items passing a counted test; each increment is one addition. -/
def ccount {α : Type} (p : α → Counted Bool) : List α → Counted ℕ
  | [] => pure 0
  | a :: as => do
    tick 1
    let b ← p a
    let n ← ccount p as
    cnat (· + ·) n (if b then 1 else 0)

lemma ccount_val {α : Type} (p : α → Counted Bool) (l : List α) :
    (ccount p l).val = (l.filter fun a => (p a).val).length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [ccount, bind_val, cnat_val, ih, List.filter_cons]
    cases (p a).val <;> simp

lemma ccount_le {α : Type} (p : α → Counted Bool) (l : List α) : (ccount p l).val ≤ l.length := by
  rw [ccount_val]; exact List.length_filter_le _ _

lemma ccount_cost {α : Type} (p : α → Counted Bool) (l : List α) {c G : ℕ}
    (h : ∀ a ∈ l, (p a).cost ≤ c) (hG : l.length ≤ 2 ^ G) :
    (ccount p l).cost ≤ l.length * (1 + c + (4 * G + 5) ^ 2) := by
  induction l with
  | nil => simp [ccount]
  | cons a as ih =>
    have h1 := h a (by simp)
    simp only [List.length_cons] at hG
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) (by omega)
    have h3 : opCost ((ccount p as).val) (if (p a).val then 1 else 0) ≤ (4 * G + 5) ^ 2 := by
      have hc := ccount_le p as
      have hs : ((ccount p as).val : ℚ) = (((ccount p as).val : ℕ) : ℚ) := rfl
      have := opCost_nat_le (G := G) (a := (ccount p as).val)
        (b := if (p a).val then 1 else 0) (by omega)
        (by split <;> simp [Nat.one_le_two_pow])
      convert this using 2
      split <;> simp
    simp only [ccount, bind_cost, tick_cost, cnat_cost, List.length_cons]
    nlinarith

/-- The number of nonzero entries, as a list count. -/
lemma hammingNorm_eq_count {a : ℕ} (x : Fin a → ℚ) :
    hammingNorm x = ((List.finRange a).filter fun i => decide (x i ≠ 0)).length := by
  rw [hammingNorm, ← List.toFinset_card_of_nodup ((List.nodup_finRange a).filter _)]
  congr 1
  ext i
  simp

/-- Charge each stored entry at the size of its backing table, plus index creation.
The count itself charges each visit and increment. -/
def chamming {a : ℕ} (rd : ℕ) (x : Fin a → ℚ) : Counted ℕ :=
  ccount (fun i => do tick (rd + 1); let b ← cisZero (x i); pure (!b)) (List.finRange a)

lemma chamming_val {a : ℕ} (rd : ℕ) (x : Fin a → ℚ) : (chamming rd x).val = hammingNorm x := by
  rw [chamming, ccount_val, hammingNorm_eq_count]
  simp

lemma chamming_cost {a : ℕ} (rd : ℕ) (x : Fin a → ℚ) {e G : ℕ} (hx : ∀ i, Fits (x i) e) (he : e ≤ G)
    (ha : a ≤ 2 ^ G) : (chamming rd x).cost ≤ a * (rd + 2 + 2 * (4 * G + 5) ^ 2) := by
  have := ccount_cost (fun i => do tick (rd + 1); let b ← cisZero (x i); pure (!b)) (List.finRange a)
    (c := rd + 1 + (4 * G + 5) ^ 2) (G := G) (fun i _ => by
      simp only [bind_cost, tick_cost, cisZero_cost, pure_cost, add_zero]
      exact Nat.add_le_add_left (opCost_le' (hx i) Fits.zero he (Nat.zero_le _)) _)
    (by simpa using ha)
  simp only [List.length_finRange] at this
  rw [chamming]
  calc _ ≤ _ := this
    _ = a * (rd + 2 + 2 * (4 * G + 5) ^ 2) := by ring

/-! ### Determinants by Laplace expansion -/

/-- The determinant by expansion along the first row; every entry read costs `rd`. -/
def cdet (rd : ℕ) : (n : ℕ) → Matrix (Fin n) (Fin n) ℚ → Counted ℚ
  | 0, _ => pure 1
  | n + 1, A => csum (fun j : Fin (n + 1) => do
      tick rd
      let d ← cdet rd n (A.submatrix Fin.succ j.succAbove)
      let x ← cmul (A 0 j) d
      if (j : ℕ) % 2 = 0 then pure x else cneg x) (List.finRange (n + 1))

lemma neg_one_pow_mul' (k : ℕ) (x : ℚ) : (-1 : ℚ) ^ k * x = if k % 2 = 0 then x else -x := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, one_mul, ite_eq_left (Nat.even_iff.mp h)]
  · rw [h.neg_one_pow, neg_one_mul, ite_eq_right (by have := Nat.odd_iff.mp h; omega)]

theorem cdet_val (rd : ℕ) : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (cdet rd n A).val = A.det
  | 0, A => by simp [cdet]
  | n + 1, A => by
    rw [cdet, csum_val, det_succ_row_zero, ← List.ofFn_eq_map, List.sum_ofFn]
    refine sum_congr rfl fun j _ => ?_
    simp only [bind_val, cmul_val, cdet_val rd n]
    rw [mul_assoc, neg_one_pow_mul']
    split <;> simp

/-- Size of an `n` by `n` determinant with entries of size `e`. -/
abbrev detBits (n e : ℕ) : ℕ := (n + 1) ^ (n + 1) * (e + 1)

lemma pow_step (n : ℕ) : (1 + (n + 1) ^ (n + 1)) * (n + 1) ≤ (n + 2) ^ (n + 2) := by
  have h1 : (n + 1) ^ (n + 1) + 1 ≤ (n + 2) ^ (n + 1) := by
    have := Nat.pow_le_pow_left (Nat.le_succ (n + 1)) (n + 1)
    have h2 : (n + 1) ^ (n + 1) < (n + 2) ^ (n + 1) :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.succ_ne_zero n)
    omega
  calc (1 + (n + 1) ^ (n + 1)) * (n + 1) ≤ (n + 2) ^ (n + 1) * (n + 1) := by
        rw [add_comm]; exact Nat.mul_le_mul_right _ h1
    _ ≤ (n + 2) ^ (n + 1) * (n + 2) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ = (n + 2) ^ (n + 2) := (pow_succ _ _).symm

lemma detBits_mono {n n' e e' : ℕ} (hn : n ≤ n') (he : e ≤ e') : detBits n e ≤ detBits n' e' :=
  Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    (by omega)

lemma le_detBits (n e : ℕ) : e ≤ detBits n e := by
  unfold detBits
  have : 1 ≤ (n + 1) ^ (n + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  nlinarith

theorem cdet_fits (rd : ℕ) {e : ℕ} :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, Fits (A i j) e) →
      Fits (cdet rd n A).val (detBits n e)
  | 0, A, _ => by simpa [cdet] using Fits.one.mono (Nat.zero_le _)
  | n + 1, A, hA => by
    have hm := cdet_fits rd (e := e) n
    rw [cdet]
    refine (csum_fits _ _ (s := e + detBits n e) fun j _ => ?_).mono ?_
    · simp only [bind_val, cmul_val]
      have hx := (hA 0 j).mul (hm (A.submatrix Fin.succ j.succAbove) fun i k => hA _ _)
      split
      · exact hx
      · simpa using hx.neg
    · simp only [List.length_finRange, detBits]
      have := pow_step n
      calc (e + (n + 1) ^ (n + 1) * (e + 1) + 1) * (n + 1)
          = (e + 1) * ((1 + (n + 1) ^ (n + 1)) * (n + 1)) := by ring
        _ ≤ (e + 1) * (n + 2) ^ (n + 2) := Nat.mul_le_mul_left _ this
        _ = _ := by ring

/-- The per-level overhead of the expansion. -/
abbrev detOver (n0 e : ℕ) : ℕ := (8 * (n0 + 2) * (detBits n0 e + 1)) ^ 2

theorem cdet_cost (rd : ℕ) {e n0 : ℕ} :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, Fits (A i j) e) → n ≤ n0 →
      (cdet rd n A).cost ≤ (n + 1) ^ (n + 1) * (rd + 3 * detOver n0 e)
  | 0, A, _, _ => by simp [cdet]
  | n + 1, A, hA, hn => by
    have ih := cdet_cost rd (e := e) (n0 := n0) n
    set D := detBits n0 e
    set H := detOver n0 e
    have hDn : detBits n e ≤ D := detBits_mono (by omega) le_rfl
    have heD : e ≤ D := le_detBits n0 e
    have hQ : (4 * D + 5) ^ 2 ≤ H := by
      simp only [H, detOver]
      apply Nat.pow_le_pow_left
      change 4 * D + 5 ≤ 8 * (n0 + 2) * (D + 1)
      nlinarith
    rw [cdet]
    have hc := csum_cost (fun j : Fin (n + 1) => do
      tick rd
      let d ← cdet rd n (A.submatrix Fin.succ j.succAbove)
      let x ← cmul (A 0 j) d
      if (j : ℕ) % 2 = 0 then pure x else cneg x) (List.finRange (n + 1))
      (c := rd + (n + 1) ^ (n + 1) * (rd + 3 * H) + 2 * H) (s := e + detBits n e)
      (fun j _ => by
        have h1 := ih (A.submatrix Fin.succ j.succAbove) (fun i k => hA _ _) (by omega)
        have hd := cdet_fits rd n (A.submatrix Fin.succ j.succAbove) (fun i k => hA _ _)
        have h2 : opCost (A 0 j) (cdet rd n (A.submatrix Fin.succ j.succAbove)).val ≤ H :=
          (opCost_le' (hA 0 j) hd heD hDn).trans hQ
        have hx := (hA 0 j).mul hd
        have h3 : opCost (A 0 j * (cdet rd n (A.submatrix Fin.succ j.succAbove)).val) 0 ≤ H := by
          refine (opCost_le' hx Fits.zero (G := 2 * D) (by omega) (Nat.zero_le _)).trans ?_
          simp only [H, detOver]
          apply Nat.pow_le_pow_left
          change 4 * (2 * D) + 5 ≤ 8 * (n0 + 2) * (D + 1)
          nlinarith
        simp only [bind_cost, tick_cost, cmul_cost, cmul_val]
        split
        · simp only [pure_cost]; omega
        · simp only [cneg_cost]; omega)
      (fun j _ => by
        simp only [bind_val, cmul_val]
        have hx := (hA 0 j).mul (cdet_fits rd n (A.submatrix Fin.succ j.succAbove) fun i k => hA _ _)
        split
        · exact hx
        · simpa using hx.neg)
    refine hc.trans ?_
    simp only [sumB, List.length_finRange]
    have hY : (2 * (e + detBits n e + 1) + 2 * ((e + detBits n e + 1) * (n + 1) + 1) + 1) ^ 2 ≤ H := by
      simp only [H, detOver]
      apply Nat.pow_le_pow_left
      have : (e + detBits n e + 1) * (n + 1) ≤ (2 * D + 1) * (n0 + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      change _ ≤ 8 * (n0 + 2) * (D + 1)
      nlinarith
    have hstep := pow_step n
    calc (n + 1) * (rd + (n + 1) ^ (n + 1) * (rd + 3 * H) + 2 * H +
          (2 * (e + detBits n e + 1) + 2 * ((e + detBits n e + 1) * (n + 1) + 1) + 1) ^ 2)
        ≤ (n + 1) * ((1 + (n + 1) ^ (n + 1)) * (rd + 3 * H)) := by
          apply Nat.mul_le_mul_left; nlinarith
      _ = ((1 + (n + 1) ^ (n + 1)) * (n + 1)) * (rd + 3 * H) := by ring
      _ ≤ (n + 2) ^ (n + 2) * (rd + 3 * H) := Nat.mul_le_mul_right _ hstep

end ThresholdCounting.Recover
