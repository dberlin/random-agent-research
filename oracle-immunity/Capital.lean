module
public import Betting

@[expose] public section

namespace Oracle
open Word

structure Calendar where
  atTime : ℕ → ℕ
  increasing : StrictMono atTime

abbrev Plan := ℕ → Price
abbrev Desk := ℕ → Plan

variable (L : Calendar) (P : Plan)

def market (j : ℕ) : Stage := ⟨L.atTime j, L.atTime (j+1), P j⟩

def book : ℕ → Price
  | 0, _ => 1
  | j+1, w => book j w * (market L P j).factor w

theorem book_pos (j : ℕ) (w : Word) : 0 < book L P j w := by
  induction j with
  | zero => norm_num [book]
  | succ j ih =>
    rw [book]
    exact mul_pos ih (lt_of_lt_of_le (by norm_num) ((market L P j).safe_factor w).1)

theorem book_closed (j : ℕ) (w : Word) (b : Bool) (h : L.atTime j ≤ len w) :
    book L P j (push w b) = book L P j w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have he : ¬ ((market L P j).start ≤ len w ∧ len w < (market L P j).stop) :=
      fun hc => (not_lt_of_ge h) hc.2
    rw [book, book, ih ((L.increasing.monotone (Nat.le_succ j)).trans h), Stage.factor, ite_eq_right he]

theorem book_fair (j : ℕ) : Fair (book L P j) := by
  induction j with
  | zero => intro w; norm_num [book]
  | succ j ih =>
    intro w
    rw [book, book, book]
    by_cases h : L.atTime j ≤ len w
    · rw [book_closed L P j w false h, book_closed L P j w true h, ← mul_add,
          (market L P j).fair_factor w]
      ring
    · have hh (b) : (market L P j).factor (push w b) = 1 := by
        apply Stage.idle; change len w+1 ≤ L.atTime j; omega
      rw [hh, hh, Stage.idle _ w (Nat.le_of_not_ge h), mul_one, mul_one, mul_one]
      exact ih w

theorem book_pad (w : Word) {j n : ℕ} (hj : len w ≤ L.atTime j) (hn : j ≤ n) :
    book L P n w = book L P j w := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [book, Stage.idle _ w (hj.trans (L.increasing.monotone hn)), mul_one, ih]

def cash (w : Word) := book L P (len w) w

theorem cash_fair : Fair (cash L P) := by
  intro w
  change book L P (len w+1) _ + book L P (len w+1) _ = 2 * book L P (len w) w
  rw [book_fair L P (len w+1) w, book_pad L P w (L.increasing.id_le (len w)) (Nat.le_succ _)]

def equity (A : Tape) (j : ℕ) := cash L P (view A (L.atTime j))

theorem equity_eq (A : Tape) (j : ℕ) :
    equity L P A j = book L P j (view A (L.atTime j)) := by
  unfold equity cash
  rw [len_view]
  exact book_pad _ _ _ (by simp) (L.increasing.id_le j)

theorem compound (A : Tape) (j : ℕ) :
    equity L P A (j+1) = equity L P A j * (market L P j).factor (view A (L.atTime (j+1))) := by
  have closed (n) (hn : L.atTime j ≤ n) :
      book L P j (view A n) = book L P j (view A (L.atTime j)) := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [view,book_closed L P j _ _ (by simpa using hn),ih]
  rw [equity_eq, book, closed _ (L.increasing.monotone (Nat.le_succ _)), equity_eq]

/-- Delaying account i until stage i is part of the algorithm, not an assumption. -/
def delay (D : Desk) (i j : ℕ) : Price := if i ≤ j then D i j else fun _ => 0

theorem dormant (D : Desk) (w : Word) (i : ℕ) (h : len w ≤ i) :
    cash L (delay D i) w = 1 := by
  have off (j) (hj : j < i) (v : Word) : (market L (delay D i) j).factor v = 1 := by
    induction v with
    | empty => rfl
    | push v b ih =>
      rw [Stage.factor, ih]
      have hz : (market L (delay D i) j).stake v = 0 := by
        simp [Stage.stake, market, delay, not_le.mpr hj]
      rw [hz]; split
      · cases b <;> norm_num [update,safe]
      · rfl
  have all (j) (hj : j ≤ i) : book L (delay D i) j w = 1 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [book, off j hj, ih (by omega), mul_one]
  exact all _ h

def reserve (i : ℕ) : ℚ := (1/2)^i

theorem reserve_pos (i : ℕ) : 0 < reserve i := by unfold reserve; positivity

theorem reserve_step (i : ℕ) : reserve (i+1) = reserve i / 2 := by
  unfold reserve; rw [pow_succ]; ring

variable (D : Desk)

def pool : ℕ → Price
  | 0, _ => 1
  | i+1, w => pool i w - reserve (i+1) + reserve (i+1) * cash L (delay D i) w

theorem pool_fair (n : ℕ) : Fair (pool L D n) := by
  induction n with
  | zero => intro w; norm_num [pool]
  | succ n ih =>
    intro w
    rw [pool, pool, pool]
    linarith [ih w, congrArg (fun x => reserve (n+1)*x) (cash_fair L (delay D n) w)]

theorem pool_lower (w : Word) (n : ℕ) : reserve n ≤ pool L D n w := by
  induction n with
  | zero => simp [reserve,pool]
  | succ n ih =>
    have hc : 0 < cash L (delay D n) w := book_pos ..
    rw [pool]
    linarith [reserve_step n, mul_pos (reserve_pos (n+1)) hc]

def mixture (w : Word) := pool L D (len w) w

theorem mixture_fair : Fair (mixture L D) := by
  intro w
  change pool L D (len w+1) _ + pool L D (len w+1) _ = 2 * pool L D (len w) w
  rw [pool_fair L D (len w+1) w, pool, dormant L D w (len w) le_rfl]
  ring

theorem mixture_pos (w : Word) : 0 < mixture L D w :=
  (reserve_pos _).trans_le (pool_lower L D w (len w))

theorem dominates (w : Word) (i : ℕ) (hi : i < len w) :
    reserve (i+1) * cash L (delay D i) w ≤ mixture L D w := by
  have aux (n : ℕ) (hn : i < n) :
      reserve (i+1) * cash L (delay D i) w + reserve n ≤ pool L D n w := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [pool]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with h | h
      · subst n; linarith [pool_lower L D w i, reserve_step i]
      · have hc : 0 < cash L (delay D n) w := book_pos ..
        linarith [ih h, reserve_step n, mul_pos (reserve_pos (n+1)) hc]
  exact (le_add_of_nonneg_right (reserve_pos _).le).trans (aux _ hi)

end Oracle
