module
public import WeightedMirror
public import WeightedPortBounds
public import WeightedWindowSum
public import WeightedMean

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Delay
open Finset Port

structure Cell where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

instance : Zero Cell := ⟨⟨0,0,0,0⟩⟩

def turn (t : ℝ) (p : Cell) : Cell :=
  ⟨-t*p.b - (1-t^2)*p.d, -t*p.a - (1-t^2)*p.c, -p.b + t*p.d, -p.a + t*p.c⟩

def mass (t : ℝ) (p : Cell) := energy t p.a p.b p.c p.d

def checkPort (s : Bool) (t v : ℝ) (p : Cell) := testLink s t p.a p.b p.c p.d v

variable {I : Type}

abbrev Mirror (I : Type) := Active I →ₗ[ℝ] Active I

def test (s : Bool) (t v : I → ℝ) : Active I :=
  if s then pack 1 (fun i => -t i*v i) v else pack 1 v (fun i => t i*v i)

def enter (t : I → ℝ) (s : ℝ) (u : I → Cell) : Active I :=
  pack s (fun i => (turn (t i) (u i)).a) (fun i => (turn (t i) (u i)).b)

def step (A : Mirror I) (t : I → ℝ) (s : ℝ) (u : I → Cell) : ℝ × (I → Cell) :=
  let y := A (enter t s u)
  (y none, fun i => ⟨y (some (i,false)), y (some (i,true)),
    (turn (t i) (u i)).c, -(turn (t i) (u i)).d⟩)

/-- At time j the scalar output is s_(j+1), but the four port entries are b_j.
Positive delays make all recursive calls refer to strictly earlier frames. -/
def frame (A : Mirror I) (r : I → ℕ) (hr : ∀ i, 0 < r i) (t : I → ℝ) (j : ℕ) :
    ℝ × (I → Cell) :=
  step A t (if _h : 0 < j then (frame A r hr t (j-1)).1 else 1)
    (fun i => if _h : r i ≤ j then (frame A r hr t (j-r i)).2 i else 0)
termination_by j
decreasing_by
  · omega
  · have := hr i; omega

variable (A : Mirror I) (r : I → ℕ) (hr : ∀ i, 0 < r i) (t : I → ℝ)

def scalar : ℕ → ℝ
  | 0 => 1
  | j+1 => (frame A r hr t j).1

def emitted (i : I) (k : ℕ) := (frame A r hr t k).2 i

def oldest (j : ℕ) (i : I) : Cell := if r i ≤ j then emitted A r hr t i (j-r i) else 0

theorem recurrence (j : ℕ) :
    (scalar A r hr t (j+1), fun i => emitted A r hr t i j) =
      step A t (scalar A r hr t j) (oldest A r hr t j) := by
  change frame A r hr t j = _
  rw [frame]
  simp only [dite_eq_ite]
  have prev : (if 0 < j then (frame A r hr t (j-1)).1 else 1) = scalar A r hr t j := by
    cases j <;> simp [scalar]
  exact congrArg (fun s => step A t s (oldest A r hr t j)) prev

variable [Fintype I]

theorem window_update (j : ℕ) (F : I → Cell → ℝ) (zero : ∀ i, F i 0 = 0) :
    (∑ i, ∑ k ∈ window (r i) (j+1), F i (emitted A r hr t i k)) =
      (∑ i, ∑ k ∈ window (r i) j, F i (emitted A r hr t i k)) +
      (∑ i, F i (emitted A r hr t i j)) - ∑ i, F i (oldest A r hr t j i) := by
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_window_succ _ _ (hr i), oldest]
  split <;> simp [zero]

#check recurrence
#print axioms recurrence
#check window_update
#print axioms window_update
end PartialComposition.Weighted.Delay
