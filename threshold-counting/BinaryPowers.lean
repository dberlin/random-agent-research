module

public import MonoTheorem1
public import ClockModel
public import RationalLoop

@[expose] public section

namespace ThresholdCounting.BinaryPowers
open Counted ProductPanel

variable {I K : Type} {J : K → Type}

def bit (c : Cube) (n : ℕ) : ℕ := if c.active n then 1 else 0

def normalize (c : Cube) (m : Monomial I) : Monomial I :=
  ⟨m.coeff, m.powers.map fun p => (p.1, bit c p.2)⟩

/-- Normalization preserves the number of factors but may shorten their digits. -/
lemma powerSize_le (c : Cube) (m : Monomial I) :
    (normalize c m).powerSize ≤ m.powerSize := by
  simp only [Monomial.powerSize, normalize, List.map_map, Function.comp_def]
  refine List.sum_map_mono _ _ _ fun p _ => ?_
  unfold bit
  split <;> simp

lemma input_le (c : Cube) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
    (g f : ∀ i, J i → Monomial I) (a : K → ℚ) (ε : ℚ)
    (h : ∀ i j, g i j = normalize c (f i j)) :
    monoInputSize io ko js g a ε ≤ monoInputSize io ko js f a ε := by
  unfold monoInputSize
  refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _) _
  refine List.sum_map_mono _ _ _ fun i _ => Nat.add_le_add_left ?_ _
  refine List.sum_map_mono _ _ _ fun j _ => ?_
  rw [h]
  exact Nat.add_le_add_right (Nat.add_le_add_left (powerSize_le c (f i j)) _) _

lemma small (c : Cube) (m : Monomial I) (p : I × ℕ) (hp : p ∈ (normalize c m).powers) :
    p.2 ≤ 1 := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  simp only [bit]; split <;> decide

lemma active_total [DecidableEq I] (c : Cube) (l : List (I × ℕ)) (i : I) :
    c.active (totalExponent (l.map fun p => (p.1, bit c p.2)) i) =
      c.active (totalExponent l i) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k,n⟩ := p
    simp only [List.map_cons, totalExponent]
    by_cases h : i = k
    · subst k
      simp only [↓reduceIte, show bit c n = (if c.active n then 1 else 0) from rfl]
      apply Bool.eq_iff_iff.mpr
      replace ih := Bool.eq_iff_iff.mp ih
      cases c <;> simp only [Cube.active, decide_eq_true_eq] at ih ⊢ <;> split <;> omega
    · simpa only [h, ↓reduceIte, zero_add] using ih

lemma support [DecidableEq I] [Fintype I] (c : Cube) (m : Monomial I) :
    (normalize c m).support c = m.support c := by
  simp only [Monomial.support, normalize, active_total]

lemma value [DecidableEq I] [Fintype I] (c : Cube) (m : Monomial I) (x : I → Bool) :
    (normalize c m).value c x = m.value c x := by
  rw [Monomial.value_eq, Monomial.value_eq, Monomial.reduced, Monomial.reduced, support]
  rfl

/-- A cell and the binary digits of its exponent, including a digit for zero. -/
def size (l : List (I × ℕ)) : ℕ := (l.map fun p => 1 + (Nat.log 2 p.2 + 1)).sum

/-- Both the parity test (remainder and comparison) and the nonzero test are
budgeted two schoolbook operations against constants at most two. The extra
four steps cover reading and writing the cons and pair. Labels are shared. -/
def scan (c : Cube) : List (I × ℕ) → Counted (List (I × ℕ))
  | [] => ⟨[], 1⟩
  | (i,n) :: l => do
    tick (4 + 2 * (Nat.log 2 n + 1 + 5)^2)
    let r ← scan c l
    pure ((i, bit c n) :: r)

lemma scan_val (c : Cube) (l : List (I × ℕ)) :
    (scan c l).val = l.map fun p => (p.1, bit c p.2) := by
  induction l with
  | nil => rfl
  | cons p l ih => obtain ⟨i,n⟩ := p; simp [scan, ih]

lemma scan_cost (c : Cube) (l : List (I × ℕ)) : (scan c l).cost ≤ 1 + 32 * size l ^ 2 := by
  induction l with
  | nil => simp [scan, size]
  | cons p l ih =>
    obtain ⟨i,n⟩ := p
    simp only [scan, bind_cost, tick_cost, pure_cost, size, List.map_cons, List.sum_cons] at ih ⊢
    ring_nf at ih ⊢
    omega

/-- Visit a roster and build a table by updates. The base table is never
queried in the result of a complete traversal. Each entry pays for visiting
the roster and creating the update; lookups are charged by the caller. -/
def tab {A : Type} [DecidableEq A] {B : A → Type} (base : ∀ i, B i)
    (g : ∀ i, Counted (B i)) : List A → Counted (∀ i, B i)
  | [] => ⟨base, 1⟩
  | i :: l => do
    tick 2
    let x ← g i
    let t ← tab base g l
    pure (Function.update t i x)

lemma tab_val {A : Type} [DecidableEq A] {B : A → Type} (base : ∀ i, B i)
    (g : ∀ i, Counted (B i)) (l : List A) (i : A) (hi : i ∈ l) :
    (tab base g l).val i = (g i).val := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    simp only [tab, bind_val, pure_val]
    by_cases h : i = j
    · subst j; rw [Function.update_self]
    · rw [Function.update_of_ne h, ih (by simpa [h] using hi)]

lemma tab_cost {A : Type} [DecidableEq A] {B : A → Type} (base : ∀ i, B i)
    (g : ∀ i, Counted (B i)) (l : List A) :
    (tab base g l).cost = 1 + (l.map fun i => 2 + (g i).cost).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [tab, bind_cost, tick_cost, pure_cost, ih, List.map_cons,
      List.sum_cons]; omega

private lemma aggregate {A : Type} (l : List A) (w u : A → ℕ) (a : ℕ)
    (h : ∀ i, u i ≤ a + 32 * w i ^ 2) :
    (l.map u).sum ≤ l.length * a + 32 * (l.map w).sum ^ 2 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hi := h i
    ring_nf at ih hi ⊢
    omega

variable [DecidableEq K] [∀ i, DecidableEq (J i)]

section Row
variable {A : Type} [DecidableEq A] (c : Cube) (o : Order A) (r : A → Monomial I)

def rowSize : ℕ := (o.items.map fun j => 1 + size (r j).powers).sum

/-- Charge a full row lookup and a length scan, then read and rebuild
the monomial record, sharing its unchanged coefficient. -/
def row : Counted (A → Monomial I) :=
  tab r (fun j => do
    tick (2 * o.items.length + 3)
    let p ← scan c (r j).powers
    pure ⟨(r j).coeff, p⟩) o.items

lemma row_val (j : A) : (row c o r).val j = normalize c (r j) := by
  unfold row
  rw [tab_val _ _ _ j (o.all j)]
  simp only [bind_val, pure_val, scan_val, normalize]

private lemma cells {T : Type} (l : List T) (w : T → ℕ) :
    (l.map fun i => 1 + w i).sum = l.length + (l.map w).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.length_cons, List.map_cons, List.sum_cons, ih]; omega

lemma row_cost : (row c o r).cost ≤ 1 + 32 * rowSize o r ^ 2 := by
  unfold row
  rw [tab_cost]
  simp only [bind_cost, tick_cost, pure_cost]
  have h := aggregate o.items (fun j => size (r j).powers)
    (fun j => 2 + (2 * o.items.length + 3 + ((scan c (r j).powers).cost + 0)))
    (2 * o.items.length + 6) (fun j => by have := scan_cost c (r j).powers; omega)
  unfold rowSize
  rw [cells]
  have hl := Nat.le_self_pow (by decide : 2 ≠ 0) o.items.length
  ring_nf at h hl ⊢
  omega

end Row

variable (c : Cube) (ko : Order K) (js : ∀ i, Order (J i)) (f : ∀ i, J i → Monomial I)

/-- One cell per comparison and term, one per factor plus its exponent digits. -/
def inputSize : ℕ := (ko.items.map fun i => 1 + rowSize (js i) (f i)).sum

/-- Look up both the local roster and the row once per comparison.
The charge also covers traversing the outer roster to get its length. -/
def run : Counted (∀ i, J i → Monomial I) :=
  tab f (fun i => do
    tick (3 * ko.items.length + 1)
    row c (js i) (f i)) ko.items

lemma run_val (i : K) (j : J i) :
    (run c ko js f).val i j = normalize c (f i j) := by
  unfold run
  rw [tab_val _ _ _ i (ko.all i)]
  exact row_val c (js i) (f i) j

lemma run_cost : (run c ko js f).cost ≤ 1 + 32 * inputSize ko js f ^ 2 := by
  unfold run
  rw [tab_cost]
  simp only [bind_cost, tick_cost]
  have h := aggregate ko.items (fun i => rowSize (js i) (f i))
    (fun i => 2 + (3 * ko.items.length + 1 + (row c (js i) (f i)).cost))
    (3 * ko.items.length + 4) (fun i => by have := row_cost c (js i) (f i); omega)
  unfold inputSize
  rw [cells]
  have hl := Nat.le_self_pow (by decide : 2 ≠ 0) ko.items.length
  ring_nf at h hl ⊢
  omega

theorem binary_powers [DecidableEq I] [Fintype I] {d : ℕ}
    (hd : ∀ i j, ((f i j).support c).card ≤ d) :
    let t := run c ko js f
    t.cost ≤ 1 + 32 * inputSize ko js f ^ 2 ∧
    ∀ i j, let m := t.val i j;
      m.coeff = (f i j).coeff ∧ m.powers.length = (f i j).powers.length ∧
      (∀ p ∈ m.powers, p.2 ≤ 1) ∧ m.support c = (f i j).support c ∧
      (m.support c).card ≤ d ∧ ∀ x, m.value c x = (f i j).value c x := by
  refine ⟨run_cost c ko js f, ?_⟩
  intro i j
  dsimp only
  rw [run_val]
  exact ⟨rfl, List.length_map _, small c _, support c _, by rw [support]; exact hd i j, value c _⟩

#print axioms binary_powers

end ThresholdCounting.BinaryPowers
