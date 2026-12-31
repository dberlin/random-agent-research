module

public import LiftFiber

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open Finset
open scoped Classical

structure Rectangles (X Y T : Type) where
  row : T → X → Prop
  col : T → Y → Prop
  color : T → Bool

namespace Rectangles
variable {X Y T : Type}

def Covers (P : Rectangles X Y T) (f : X → Y → Option Bool) :=
  ∀ x y b, f x y = some b → ∃ i, P.row i x ∧ P.col i y ∧ P.color i = b ∧
    ∀ j, P.row j x → P.col j y → j = i

lemma unambiguous {P : Rectangles X Y T} {f : X → Y → Option Bool} (h : P.Covers f)
    (b : Bool) {x : X} {y : Y} {a : Bool} (e : f x y = some a) :
    (a = b ↔ ∃ i, P.row i x ∧ P.col i y ∧ P.color i = b) ∧
    (∀ i j, P.row i x → P.col i y → P.row j x → P.col j y → i = j) := by
  obtain ⟨i,r,c,d,u⟩ := h x y a e
  refine ⟨⟨fun eq => ⟨i,r,c,d.trans eq⟩,?_⟩,fun s t sr sc tr tc => (u s sr sc).trans (u t tr tc).symm⟩
  rintro ⟨j,hj,hk,hb⟩
  rw [u j hj hk] at hb
  exact d.symm.trans hb

variable [Fintype T] [Fintype Y]

/-- The signed sum of rectangle indicators is constrained only on legal
    pairs. In particular, the completion is not assumed unit bounded. -/
theorem completion {P : Rectangles X Y T} {f : X → Y → Option Bool} (h : P.Covers f) :
    ∃ R : Matrix X Y ℝ, R.rank ≤ Fintype.card T ∧ ∀ x y b, f x y = some b → R x y = sgn b := by
  let U : Matrix X T ℝ := Matrix.of fun x i => if P.row i x then sgn (P.color i) else 0
  let W : Matrix T Y ℝ := Matrix.of fun i y => if P.col i y then 1 else 0
  refine ⟨U*W,(Matrix.rank_mul_le_left U W).trans U.rank_le_card_width,?_⟩
  intro x y b e
  obtain ⟨i,hr,hc,d,u⟩ := h x y b e
  rw [Matrix.mul_apply,sum_eq_single_of_mem i (mem_univ _)]
  · simp [U,W,hr,hc,d]
  intro j _ ne
  by_cases r : P.row j x
  · have nc : ¬P.col j y := fun c => ne (u j r c)
    simp [W,nc]
  · simp [U,r]

end Rectangles

/-- Both outputs have an unambiguous guess over one common index set,
    and the matrix has an exact rank-bounded completion. -/
def Upper {I : Type} [Fintype I] (f : Promise (Cube I)) (n : ℕ) :=
  (∃ T : Type, ∃ ft : Fintype T, @Fintype.card T ft ≤ n ∧
    ∃ P : Rectangles (Alice I (Fin 2)) (Bob I (Fin 2)) T, P.Covers (fun x y => f (gadget x y))) ∧
  ∃ R : Matrix (Alice I (Fin 2)) (Bob I (Fin 2)) ℝ, R.rank ≤ n ∧
    ∀ x y b, f (gadget x y) = some b → R x y = sgn b

end PartialComposition.Pattern
