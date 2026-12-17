module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Finite fair-coin conditional expectations, and an exactly fair guarded stake.
The computable factor only reads `estimate`; `mean` is for its analysis. -/
namespace Oracle

inductive Word where
  | empty
  | push (w : Word) (b : Bool)

open Word
abbrev Tape := ℕ → Bool
abbrev Price := Word → ℚ

def len : Word → ℕ
  | empty => 0
  | push w _ => len w + 1

def view (A : Tape) : ℕ → Word
  | 0 => empty
  | n+1 => push (view A n) (A n)

@[simp] theorem len_view (A : Tape) (n : ℕ) : len (view A n) = n := by
  induction n <;> simp_all [view, len]

def Fair (D : Price) : Prop := ∀ w, D (push w false) + D (push w true) = 2 * D w

def Wins (D : Price) (A : Tape) : Prop := ∀ c : ℚ, ∃ n, c < D (view A n)

def mean (f : Price) : ℕ → Price
  | 0, w => f w
  | n+1, w => (mean f n (push w false) + mean f n (push w true)) / 2

def bit (b : Bool) : ℚ := if b then 1 else 0

structure Test where
  select : Word → Bool
  target : Word → Bool

def Test.plus (T : Test) (w : Word) := bit (T.select w && T.target w)
def Test.minus (T : Test) (w : Word) := bit (T.select w && !T.target w)
def Test.agree (T : Test) (w : Word) := bit (T.select w == T.target w)
def Test.yes (T : Test) (w : Word) := bit (T.target w)
def Test.reward (T : Test) (w : Word) := (T.plus w - T.minus w) / 4

theorem mean_diff (T : Test) (n : ℕ) (w : Word) :
    mean T.reward n w = (mean T.plus n w - mean T.minus n w) / 4 := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [mean, ih]; ring

theorem mean_agreement (T : Test) (n : ℕ) (w : Word) :
    4 * mean T.reward n w = mean T.agree n w + mean T.yes n w - 1 := by
  induction n generalizing w with
  | zero =>
    simp only [mean, Test.reward, Test.plus, Test.minus, Test.agree, Test.yes]
    cases T.select w <;> cases T.target w <;> norm_num [bit]
  | succ n ih =>
    simp only [mean]
    linarith [ih (push w true), ih (push w false)]

theorem mean_bounded (T : Test) (n : ℕ) (w : Word) :
    -1/4 ≤ mean T.reward n w ∧ mean T.reward n w ≤ 1/4 := by
  induction n generalizing w with
  | zero =>
    simp only [mean, Test.reward, Test.plus, Test.minus]
    cases T.select w <;> cases T.target w <;> norm_num [bit]
  | succ n ih =>
    simp only [mean]
    obtain ⟨h₁,h₂⟩ := ih (push w false)
    obtain ⟨h₃,h₄⟩ := ih (push w true)
    constructor <;> linarith

/-- A guard depends on both children, and never on which bit is about to be read. -/
def safe (c s : ℚ) : Prop := 1/4 ≤ c-s ∧ c-s ≤ 7/4 ∧ 1/4 ≤ c+s ∧ c+s ≤ 7/4
instance (c s : ℚ) : Decidable (safe c s) := by unfold safe; infer_instance

def update (c s : ℚ) (b : Bool) : ℚ :=
  if safe c s then (if b then c+s else c-s) else c

theorem update_fair (c s : ℚ) : update c s false + update c s true = 2*c := by
  by_cases h : safe c s <;> simp [update, h] <;> ring

theorem update_safe (c s : ℚ) (b : Bool) (hc : 1/4 ≤ c ∧ c ≤ 7/4) :
    1/4 ≤ update c s b ∧ update c s b ≤ 7/4 := by
  by_cases h : safe c s
  · cases b
    · simpa [update,h] using And.intro h.1 h.2.1
    · simpa [update,h] using h.2.2
  · simpa [update,h] using hc

structure Stage where
  start : ℕ
  stop : ℕ
  estimate : Price

def Stage.stake (S : Stage) (w : Word) :=
  (S.estimate (push w true) - S.estimate (push w false)) / 2

def Stage.factor (S : Stage) : Price
  | empty => 1
  | push w b => if S.start ≤ len w ∧ len w < S.stop then
      update (S.factor w) (S.stake w) b else S.factor w

theorem Stage.safe_factor (S : Stage) (w : Word) :
    1/4 ≤ S.factor w ∧ S.factor w ≤ 7/4 := by
  induction w with
  | empty => norm_num [factor]
  | push w b ih => rw [factor]; split; exact update_safe _ _ _ ih; exact ih

theorem Stage.fair_factor (S : Stage) : Fair S.factor := by
  intro w
  rw [factor, factor]
  split
  · exact update_fair _ _
  · ring

theorem Stage.idle (S : Stage) (w : Word) (h : len w ≤ S.start) : S.factor w = 1 := by
  induction w with
  | empty => rfl
  | push w b ih =>
    simp only [len] at h
    rw [factor, ite_eq_right (by omega), ih (by omega)]

theorem Stage.done (S : Stage) (A : Tape) {n : ℕ} (h : S.stop ≤ n) :
    S.factor (view A n) = S.factor (view A S.stop) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [view, factor, len_view, ite_eq_right (by omega), ih]

/-- One-step centering. The two approximation errors are averaged, not added. -/
theorem step_error {c root x y a b e E : ℚ} (bit' : Bool)
    (hx : |a-x| ≤ e) (hy : |b-y| ≤ e)
    (hc : |c - (1 + (x+y)/2 - root)| ≤ E)
    (hr : -1/4 ≤ root ∧ root ≤ 1/4) (hsmall : E+e ≤ 1/4)
    (h₀ : -1/4 ≤ x ∧ x ≤ 1/4) (h₁ : -1/4 ≤ y ∧ y ≤ 1/4) :
    |update c ((b-a)/2) bit' - (1 + (if bit' then y else x) - root)| ≤ E+e := by
  rw [abs_le] at hx hy hc ⊢
  have hleft : |c-(b-a)/2-(1+x-root)| ≤ E+e := by
    rw [abs_le]; constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hc.1,hc.2]
  have hright : |c+(b-a)/2-(1+y-root)| ≤ E+e := by
    rw [abs_le]; constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hc.1,hc.2]
  rw [abs_le] at hleft hright
  have hs : safe c ((b-a)/2) := by
    unfold safe
    refine ⟨?_,?_,?_,?_⟩ <;>
      linarith only [hleft.1,hleft.2,hright.1,hright.2,hr.1,hr.2,h₀.1,h₀.2,h₁.1,h₁.2,hsmall]
  cases bit'
  · simpa [update,hs] using hleft
  · simpa [update,hs] using hright

def Accurate (S : Stage) (T : Test) (e : ℚ) := ∀ w,
    S.start < len w → len w ≤ S.stop → |S.estimate w - mean T.reward (S.stop-len w) w| ≤ e

theorem track (S : Stage) (T : Test) (A : Tape) {e : ℚ} (he : 0 ≤ e)
    (err : Accurate S T e) (small : (S.stop : ℚ)*e ≤ 1/4)
    {n : ℕ} (h : S.start ≤ n) (hn : n ≤ S.stop) :
    |S.factor (view A n) - (1 + mean T.reward (S.stop-n) (view A n) -
      mean T.reward (S.stop-S.start) (view A S.start))| ≤ ((n-S.start : ℕ) : ℚ)*e := by
  induction n, h using Nat.le_induction with
  | base => rw [S.idle _ (by simp)]; simp
  | succ n h ih =>
    have hle : ((n-S.start : ℕ) : ℚ)*e + e ≤ 1/4 := by
      rw [← add_one_mul]
      apply le_trans _ small
      apply mul_le_mul_of_nonneg_right _ he
      exact_mod_cast (show n-S.start+1 ≤ S.stop by omega)
    have prev := ih (by omega)
    rw [show S.stop-n = S.stop-(n+1)+1 by omega, mean] at prev
    have child (b : Bool) := err (push (view A n) b) (by simp [len]; omega) (by simp [len]; omega)
    simp only [len,len_view] at child
    rw [view, Stage.factor, len_view, ite_eq_left ⟨h,by omega⟩,
        show n+1-S.start = n-S.start+1 by omega, Nat.cast_add, Nat.cast_one, add_one_mul]
    have result := step_error (A n) (child false) (child true) prev (mean_bounded ..) hle
      (mean_bounded ..) (mean_bounded ..)
    cases hb : A n <;> simpa [hb, Stage.stake] using result

end Oracle
