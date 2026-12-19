module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! The first bit is the input, the second says whether it is revealed. -/
namespace CriticalMemory
noncomputable section

abbrev Letter := Bool × Bool
abbrev Word := List Letter

structure Source where
  a : ℝ
  r : ℝ
  ha : 0 < a
  ha' : a < 1
  hr : 0 < r
  hr' : r < 1

def wt (p : Source) (x : Bool) : ℝ := if x then 1 - p.a else p.a
def mass (p : Source) (x : Letter) : ℝ := wt p x.1 * (if x.2 then p.r else 1 - p.r)
def fac (p : Source) (x : Letter) : ℝ := wt p x.1 * (if x.2 then 2 else 1)
def z (p : Source) (x : Letter) : ℝ := Real.log (fac p x)
def mean (p : Source) (f : Letter → ℝ) : ℝ := ∑ x : Letter, mass p x * f x
def variance (p : Source) : ℝ := mean p (fun x => z p x ^ 2)

def expect (p : Source) : ℕ → (Word → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => mean p fun x => expect p n (fun xs => f (x :: xs))

def clip (h v : ℝ) : ℝ := min h (max 0 v)

def gain (p : Source) (h : ℝ) : ℝ → Word → ℝ
  | _, [] => 0
  | c, x :: xs => max 0 (z p x - c) + gain p h (clip h (c - z p x)) xs

abbrev Layer (S : Type) := (S → Bool) × (S → Bool → S)
abbrev Machine (S : Type) := ℕ → Layer S

/-- Likelihood evaluated on the actual observation; `s` and `t` are the
actual and competing initial states. Time counts down to zero. -/
def like {S : Type} (p : Source) (T : Machine S) : ℕ → S → S → Word → ℝ
  | 0, _, _, _ => 1
  | _+1, _, _, [] => 1
  | n+1, s, t, x :: xs => ∑ b : Bool, wt p b *
      (if x.2 then (if (b ^^ (T n).1 t) = (x.1 ^^ (T n).1 s) then 2 else 0) else 1) *
      like p T n ((T n).2 s x.1) ((T n).2 t b) xs

def divergence {S : Type} (p : Source) (T : Machine S) (n : ℕ) (s : S) : ℝ :=
  expect p n (fun xs => Real.log (like p T n s s xs))

variable (p : Source)

lemma wt_pos (b : Bool) : 0 < wt p b := by
  cases b <;> simp [wt, p.ha, p.ha']

lemma mass_pos (x : Letter) : 0 < mass p x := by
  apply mul_pos (wt_pos p x.1)
  split
  · exact p.hr
  · exact sub_pos.mpr p.hr'

lemma fac_pos (x : Letter) : 0 < fac p x := by
  apply mul_pos (wt_pos p x.1)
  split <;> norm_num

lemma mean_mono {f g : Letter → ℝ} (hg : ∀ x, f x ≤ g x) : mean p f ≤ mean p g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hg x) (mass_pos p x).le

@[simp] lemma mean_const (v : ℝ) : mean p (fun _ => v) = v := by
  simp [mean, Fintype.sum_prod_type, mass, wt]
  ring

lemma mean_add (f g : Letter → ℝ) : mean p (fun x => f x + g x) = mean p f + mean p g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

lemma mean_mul (c : ℝ) (f : Letter → ℝ) : mean p (fun x => c * f x) = c * mean p f := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma expect_mono (n : ℕ) {f g : Word → ℝ} (hg : ∀ xs, f xs ≤ g xs) :
    expect p n f ≤ expect p n g := by
  induction n generalizing f g with
  | zero => exact hg []
  | succ n ih => exact mean_mono p fun x => ih (fun xs => hg (x :: xs))

@[simp] lemma expect_const (n : ℕ) (c : ℝ) : expect p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [expect, ih, mean_const]

lemma expect_add (n : ℕ) (f g : Word → ℝ) :
    expect p n (fun x => f x + g x) = expect p n f + expect p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [expect, ih, mean_add]

lemma expect_mul (n : ℕ) (c : ℝ) (f : Word → ℝ) :
    expect p n (fun x => c * f x) = c * expect p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [expect, ih, mean_mul]

end
end CriticalMemory
