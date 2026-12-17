module

public import Mathlib.Data.List.Lex

@[expose] public section

/-! Scores are mathematical postorder words, not the comparison algorithm. -/
namespace LinearAvoid

structure Codec (X : Type) (k : ℕ) where
  pack : X → List Bool
  read : List Bool → X
  size : ∀ x, (pack x).length = k
  round : ∀ x, read (pack x) = x

abbrev Head (n : ℕ) (X : Type) := Fin (n+1) × X
abbrev Stack (X : Type) := List (ℕ × X)

structure Model (n L : ℕ) (X : Type) where
  pos : 0 < n
  wide : 0 < L
  word : Codec X n
  head : Codec (Head n X) L
  index : X → ℕ
  bit : X → ℕ → Bool
  address : List ℕ → X
  flip : X → X
  changes : ∀ x, flip x ≠ x
  g : X → X × Bool

variable {n L : ℕ} {X : Type} (m : Model n L X)

def grow (g : X → X × Bool) : ℕ → X → List Bool → X × List Bool
  | 0, x, bs => (x, bs)
  | t+1, x, bs => grow g t (g x).1 ((g x).2 :: bs)

def branch (z : X) : X × X :=
  let w := grow m.g n z []
  (m.word.read w.2, w.1)

def trace (z : X) : ℕ → X
  | 0 => z
  | d+1 => let a := branch m (trace z d)
           if m.bit z d then a.2 else a.1

def marks (s : Stack X) := s.map Prod.fst

def target (a : List ℕ) := m.flip (trace m (m.address a) n)

def special (z : X) : Head n X := (⟨n, by omega⟩, z)

def splitHead (z : X) : X × Head n X :=
  let w := grow m.g L z []
  (w.1, m.head.read w.2)

/-- The top mark is at level d precisely when this is a right turn. -/
def pop (d : ℕ) (p : Head n X) : Option (X × Head n X) :=
  if p.1.val = n then
    if m.bit p.2 d then some ((branch m (trace m p.2 d)).1, p) else none
  else if p.1.val = d then some (splitHead m p.2) else none

def stack : ℕ → Head n X → Stack X
  | 0, _ => []
  | d+1, p => match pop m d p with
    | none => stack d p
    | some (y,q) => (d,y) :: stack d q

def route (z : X) : ℕ → List ℕ
  | 0 => []
  | d+1 => if m.bit z d then d :: route z d else route z d

theorem special_marks (z : X) (d : ℕ) :
    marks (stack m d (special z)) = route m z d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases b : m.bit z d <;> simp [stack, pop, special, route, b, marks] at ih ⊢ <;> exact ih

theorem push_stack (d : Fin n) (z : X) (k : ℕ) (hk : d.val < k) :
    stack m k (d.castSucc,z) = (d.val,(splitHead m z).1) :: stack m d.val (splitHead m z).2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hn := d.isLt.ne
    by_cases h : d.val = k
    · subst k; simp [stack, pop, hn]
    · rw [stack, show pop m k (d.castSucc,z) = none by simp [pop, hn, h]]
      exact ih (by omega)

variable [DecidableEq X]

/-- Blue tokens start with 0, the end marker with 1, red tokens with 2. -/
def tree : ℕ → List ℕ → X → List ℕ
  | 0, a, x => [if x = target m a then 0 else 2, m.index x]
  | h+1, a, x =>
    let b := branch m x
    tree h a b.1 ++ tree h ((n-(h+1)) :: a) b.2 ++ [0, m.index x]

def past : Stack X → List ℕ
  | [] => []
  | (d,y) :: s => past s ++ tree m (n-(d+1)) (marks s) y

def history (d : ℕ) (s : Stack X) (x : X) :=
  past m s ++ tree m (n-d) (marks s) x

theorem prefix_trace (z : X) (d : ℕ) (hd : d ≤ n) :
    ∃ rest, tree m n [] z = history m d (stack m d (special z)) (trace m z d) ++ rest := by
  induction d with
  | zero => exact ⟨[], by simp [history, stack, past, marks, trace]⟩
  | succ d ih =>
    obtain ⟨r,hr⟩ := ih (by omega)
    unfold history at hr ⊢
    rw [hr, show n-d = n-(d+1)+1 by omega, tree, show n-(n-(d+1)+1) = d by omega]
    cases b : m.bit z d
    · refine ⟨tree m (n-(d+1)) (d :: marks (stack m d (special z)))
        (branch m (trace m z d)).2 ++ [0,m.index (trace m z d)] ++ r, ?_⟩
      simp [stack, special, pop, trace, b, List.append_assoc]
    · refine ⟨[0,m.index (trace m z d)] ++ r, ?_⟩
      simp [stack, special, pop, trace, b, past, marks, List.append_assoc]

def score (s : List ℕ) (j : ℕ) := s ++ [1,j]

theorem lower_stage (s : List ℕ) {i j : ℕ} (h : i < j) : score s i < score s j :=
  List.Lex.append_left _ (.cons (.rel h)) s

theorem blue_before (s t : List ℕ) (i j : ℕ) : score (s ++ 0 :: t) i < score s j := by
  unfold score
  rw [List.append_assoc]
  exact List.Lex.append_left _ (.rel (by decide : 0 < 1)) s

theorem diagonal (inv : ∀ z, m.address (route m z n) = z) (z : X) (i j : ℕ) :
    let s := stack m n (special z)
    score (history m n s (target m (marks s))) i < score (tree m n [] z) j := by
  obtain ⟨r,hr⟩ := prefix_trace m z n le_rfl
  have bad : trace m z n ≠ target m (marks (stack m n (special z))) := by
    rw [special_marks, target, inv]; exact (m.changes _).symm
  dsimp only
  rw [hr]
  simp only [history, Nat.sub_self, tree, ite_eq_right bad, score, List.append_assoc]
  exact List.Lex.append_left _ (.rel (by decide : 0 < 2)) _

#print axioms push_stack
#print axioms prefix_trace
#print axioms diagonal
end LinearAvoid
