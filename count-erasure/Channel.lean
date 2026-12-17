module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! Finite causal bit permutations and likelihood ratios against a fair erased word. -/
namespace CountErasure
noncomputable section

abbrev Word := List (Option Bool)

/-- Average a function of the erased word, under fair source bits. -/
def avg (p : ℝ) : ℕ → (Word → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => avg p n fun w => p * f (none :: w) +
      (1-p)/2 * (f (some false :: w) + f (some true :: w))

lemma avg_add (p : ℝ) (n : ℕ) (f g : Word → ℝ) :
    avg p n (fun w => f w + g w) = avg p n f + avg p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    rw [← ih]
    congr 1; funext; ring

lemma avg_mul (p : ℝ) (n : ℕ) (c : ℝ) (f : Word → ℝ) :
    avg p n (fun w => c * f w) = c * avg p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    rw [← ih]
    congr 1; funext; ring

lemma avg_const (p : ℝ) (n : ℕ) (x : ℝ) : avg p n (fun _ => x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [avg, show p*x + (1-p)/2*(x+x) = x by ring, ih]

/-- Each internal node chooses a flip before reading its input. Its children
    correspond to the input, not the transmitted bit. -/
inductive Tree where
  | leaf
  | node (flip : Bool) (left right : Tree)

def Depth : ℕ → Tree → Prop
  | 0, .leaf => True
  | n+1, .node _ l r => Depth n l ∧ Depth n r
  | _, _ => False

/-- `a` and `b` are the probabilities of input zero and one. An erased head
    retains both children; a revealed head has fair reference mass 1/2. -/
def likelihood (a b : ℝ) : Tree → Word → ℝ
  | .leaf, _ => 1
  | .node _ _ _, [] => 1
  | .node _ l r, none :: w => a * likelihood a b l w + b * likelihood a b r w
  | .node s l r, some y :: w =>
    if y = s then 2*a * likelihood a b l w else 2*b * likelihood a b r w

def cubic (p a b : ℝ) (n : ℕ) (T : Tree) :=
  avg p n fun w => likelihood a b T w ^ 3

abbrev Rule := ℕ → ℕ → Bool

/-- The clock and the number of preceding input ones are the only inputs. -/
def counter (f : Rule) (t k : ℕ) : ℕ → Tree
  | 0 => .leaf
  | n+1 => .node (f t k) (counter f (t+1) k n) (counter f (t+1) (k+1) n)

lemma counter_depth (f : Rule) (n t k : ℕ) : Depth n (counter f t k n) := by
  induction n generalizing t k with
  | zero => trivial
  | succ n ih => exact ⟨ih _ _, ih _ _⟩

end
end CountErasure
