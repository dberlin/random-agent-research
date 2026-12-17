import Superlinear

noncomputable section
namespace Discovery
open GrowingBudget Finset
open scoped Classical
variable {m n N r w : ℕ}

/-- The tested coordinates of a segment, in the numbering of the prescribed set. -/
def support (e : Fin n ↪ Fin m) (l : List (Test m)) :=
  univ.filter fun j => e j ∈ l.map Prod.fst

/-- The outside coordinates are held at `z`, the inside coordinates supplied by `x`. -/
def fill (e : Fin n ↪ Fin m) (z : Input m) (x : Input n) : Input m := fun i =>
  if h : ∃ j, e j = i then x h.choose else z i

@[simp] theorem fill_apply (e : Fin n ↪ Fin m) (z : Input m) (x : Input n) (j : Fin n) :
    fill e z x (e j) = x j := by
  unfold fill
  have h : ∃ k, e k = e j := ⟨j,rfl⟩
  rw [dite_eq_left h]
  exact congrArg x (e.injective h.choose_spec)

theorem fill_outside (e : Fin n ↪ Fin m) (z : Input m) (x : Input n) {i : Fin m}
    (hi : ¬∃ j, e j = i) : fill e z x i = z i := dite_eq_right hi

/-- Only the cut nodes are fixed; neither edge count nor test count is fixed. -/
def Cut (P : Program m N) (e : Fin n ↪ Fin m) (w : ℕ) (v : Fin (r+1) → Fin N) (x : Input m) :=
  v 0 = P.source ∧ v (Fin.last r) = P.sink ∧ ∀ i : Fin r, ∃ l,
    P.Path (v i.castSucc) (v i.succ) l ∧ Program.Hits x l ∧ (support e l).card ≤ w

/-- A product on the projected cube, with no arithmetic conditions. -/
def SliceProduct (e : Fin n ↪ Fin m) (z : Input m) (P : Program m N)
    (A B : Finset (Fin n)) (x : Input n) :=
  ∃ (U : Finset (Bits A)) (V : Finset (Bits B)),
    side A.card ≤ U.card ∧ side B.card ≤ V.card ∧
    ∀ u ∈ U, ∀ v ∈ V, P.Accept N (fill e z (box A B x u v))

end Discovery
