module
public import SudanCore
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max

@[expose] public section
noncomputable section
open Finset
namespace Sudan.Eliminate
variable {I K : Type} [LinearOrder I] [Field K] [DecidableEq K]

/-- Only the active columns participate in the dot product. -/
def dot (S : Finset I) (r x : I → K) : K := ∑ j ∈ S, r j * x j

def reduce (p : I) (r a : I → K) : I → K := fun j => a j - (a p / r p) * r j

def back (S : Finset I) (p : I) (r w : I → K) : I → K :=
  fun j => if j = p then -(dot (S.erase p) r w)/r p else w j

omit [DecidableEq K] in
theorem back_eq (r a w : I → K) {p : I} {S : Finset I} (hp : p ∈ S) :
    dot S a (back S p r w) = dot (S.erase p) (reduce p r a) w := by
  unfold dot
  rw [← add_sum_erase S _ hp]
  have he : (∑ j ∈ S.erase p, a j * back S p r w j) = ∑ j ∈ S.erase p, a j * w j := by
    exact sum_congr rfl fun j hj => by rw [back,ite_eq_right (mem_erase.mp hj).1]
  rw [he,back,ite_eq_left rfl]
  simp only [reduce,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,dot]
  ring

/-- An underdetermined homogeneous system. First nonzero pivot on each
row; the first remaining free variable is one and the others are zero. -/
def solve (S : Finset I) (rows : List (I → K)) : I → K :=
  match rows with
  | [] => if h : S.Nonempty then fun j => if j = S.min' h then 1 else 0 else 0
  | r :: rs =>
    let support := S.filter (fun i => r i ≠ 0)
    if h : support.Nonempty then
      let p := support.min' h
      let w := solve (S.erase p) (rs.map (reduce p r))
      back S p r w
    else solve S rs
termination_by rows.length

theorem correct (S : Finset I) (rows : List (I → K)) (room : rows.length < S.card) :
    (∃ i ∈ S, solve S rows i ≠ 0) ∧ ∀ r ∈ rows, dot S r (solve S rows) = 0 := by
  match rows with
  | [] =>
    have h := card_pos.mp room
    rw [solve,dite_eq_left h]
    exact ⟨⟨_,min'_mem S h,by simp⟩,by simp⟩
  | r :: rs =>
    rw [solve]
    dsimp only
    split
    next h =>
      let p := (S.filter (fun i => r i ≠ 0)).min' h
      have hmem : p ∈ S.filter (fun i => r i ≠ 0) := min'_mem _ h
      obtain ⟨hp,nz⟩ := mem_filter.mp hmem
      have sub : (rs.map (reduce p r)).length < (S.erase p).card := by
        rw [card_erase_of_mem hp,List.length_map]
        rw [List.length_cons] at room
        omega
      obtain ⟨⟨i,hi,hn⟩,hw⟩ := correct (S.erase p) (rs.map (reduce p r)) sub
      refine ⟨⟨i, mem_of_mem_erase hi, ?_⟩,?_⟩
      · rw [back,ite_eq_right (mem_erase.mp hi).1]
        exact hn
      · intro a ha
        rw [back_eq _ _ _ hp]
        rcases List.mem_cons.mp ha with rfl | ha
        · simp [dot,reduce,div_self nz]
        · exact hw _ (List.mem_map_of_mem ha)
    next h =>
      obtain ⟨w,hw⟩ := correct S rs (by simp only [List.length_cons] at room; omega)
      refine ⟨w,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact sum_eq_zero fun j hj => mul_eq_zero_of_left
          (by by_contra e; exact h ⟨j,mem_filter.mpr ⟨hj,e⟩⟩) _
      · exact hw _ ha
termination_by rows.length

/-- Per-row dense allocation bound: scanning columns, pivot lookup,
three field operations per remaining matrix entry and the backward dot.
The upper-bound recurrence uses the initial number of columns throughout. -/
def work (cols : ℕ) : ℕ → ℕ
  | 0 => 3*(cols+1)
  | n+1 => 10*(cols+1)*(n+2) + work cols n

theorem work_bound (cols n : ℕ) : work cols n ≤ 10*(cols+1)*(n+1)^2 := by
  induction n with
  | zero => simp [work]
  | succ n ih => rw [work]; nlinarith

end Sudan.Eliminate
