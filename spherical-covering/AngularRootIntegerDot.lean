module

public import AngularRootTransform

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.IntegerMatrix
open Finset

/-- Traverse both rows once. Missing coefficients are zero; there are no
indexed lookups in the arithmetic evaluated by the kernel. -/
def dot : List ℤ → List ℤ → ℤ
  | [], _ | _, [] => 0
  | a::as, b::bs => a*b + dot as bs

lemma dot_eq (u v : List ℤ) : dot u v =
    ∑ j ∈ range u.length, u[j]?.getD 0 * v[j]?.getD 0 := by
  induction u generalizing v with
  | nil => simp [dot]
  | cons a u ih =>
    cases v with
    | nil => simp [dot]
    | cons b v =>
      rw [List.length_cons,sum_range_succ',dot,ih]
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,add_comm]

/-- A fused signed row addition with zero padding. -/
def axpy (a : ℤ) : List ℤ → List ℤ → List ℤ
  | [], v => v
  | b::u, [] => (b::u).map (a * ·)
  | b::u, c::v => (a*b+c) :: axpy a u v

private lemma axpy_eq (a : ℤ) (u v : List ℤ) (j : ℕ) :
    (axpy a u v)[j]?.getD 0 = a*u[j]?.getD 0 + v[j]?.getD 0 := by
  induction u generalizing v j with
  | nil => simp [axpy]
  | cons b u ih =>
    cases v with
    | nil =>
      rw [axpy,List.getElem?_map]
      cases (b::u)[j]? <;> simp
    | cons c v =>
      cases j with
      | zero => rfl
      | succ j => exact ih v j

/-- Multiply a time-basis row by the lattice directly, skipping entire
zero-weight rows (the time basis is triangular). The resulting row is
shared by every spatial dot product; no transpose is needed. -/
def left : List ℤ → List (List ℤ) → List ℤ
  | [], _ | _, [] => []
  | a::u, r::p => if a = 0 then left u p else axpy a r (left u p)

lemma left_eq (u : List ℤ) (p : List (List ℤ)) (j : ℕ) :
    (left u p)[j]?.getD 0 =
      ∑ a ∈ range u.length, u[a]?.getD 0 * (p[a]?.getD [])[j]?.getD 0 := by
  induction u generalizing p with
  | nil => simp [left]
  | cons a u ih =>
    cases p with
    | nil => simp [left]
    | cons r p =>
      rw [List.length_cons,sum_range_succ',left]
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
      split
      · next h => simp [h,ih]
      · rw [axpy_eq,ih,add_comm]

end SphericalCovering.AngularLoss.AngularRoot.Cell.IntegerMatrix
