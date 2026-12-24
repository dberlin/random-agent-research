module

public import Band
public import SplitBoundary

@[expose] public section
namespace GeodesicConsensus.MarkedParity
open Finset Split
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def colour (r w m : ℕ) := if w < r then false else if r < w then true else decide (m%2 = 1)

def table (J : Finset I) (r : ℕ) (x : Word I) := colour r (ones x) (red J x)

omit [DecidableEq I] in
theorem band (J : Finset I) (r s : ℕ) : Band (table J r) r s := by
  constructor
  · intro x h; simp [table,colour,h]
  · intro x h; simp [table,colour,show ¬ones x < r by omega,show r < ones x by omega]

/-- The value on the middle layer is m+1. Round towards the only parity
    that can change colour across each of the two adjacent layers. -/
private def height (r w m : ℕ) : ℕ :=
  if w+1 < r then m+2 else if w < r then m+2-m%2 else if w = r then m+1
  else if w = r+1 then m+1-m%2 else m

private lemma step (r w m k : ℕ) (lo : m ≤ k) (hi : k ≤ m+1) :
    let j := jump (colour r w m) (colour r (w+1) k)
    height r w m + j ≤ height r (w+1) k + 1 ∧ height r (w+1) k + j ≤ height r w m + 1 := by
  by_cases left : w+1 < r
  · have same : colour r w m = colour r (w+1) k := by
      simp [colour,left,show w < r by omega]
    simp only [same,jump,ite_true,height]
    split_ifs <;> omega
  by_cases right : r < w
  · have same : colour r w m = colour r (w+1) k := by
      simp [colour,right,show r < w+1 by omega,show ¬w < r by omega,show ¬w+1 < r by omega]
    simp only [same,jump,ite_true,height]
    split_ifs <;> omega
  rcases (show w+1 = r ∨ w = r by omega) with h|h
  · subst r
    by_cases odd : k%2 = 1 <;> simp [colour,height,jump,odd] <;> omega
  · subst r
    have far : ¬w+1+1 < w := by omega
    by_cases odd : m%2 = 1 <;> simp [colour,height,jump,odd,far] <;> omega

private lemma move (J : Finset I) (x : Word I) (i : I) (h : x i = false) :
    ones (flip x i) = ones x+1 ∧ red J x ≤ red J (flip x i) ∧ red J (flip x i) ≤ red J x+1 := by
  have w := ones_flip x i
  refine ⟨by simpa [h] using w,?_⟩
  unfold red
  by_cases mem : i ∈ J
  · have away : ∑ j ∈ J.erase i, (flip x i j).toNat = ∑ j ∈ J.erase i, (x j).toNat := by
      refine sum_congr rfl fun j hj => ?_
      rw [flip,ite_eq_right (mem_erase.mp hj).1]
    rw [← sum_erase_add _ _ mem,← sum_erase_add J (fun j => (flip x i j).toNat) mem,away]
    simp [flip,h]
  · have same : ∑ j ∈ J, (flip x i j).toNat = ∑ j ∈ J, (x j).toNat := by
      refine sum_congr rfl fun j hj => ?_
      rw [flip,ite_eq_right (show j ≠ i by rintro rfl; contradiction)]
    rw [same]; omega

private def value (J : Finset I) (r : ℕ) (x : Word I) := height r (ones x) (red J x)

private lemma up (J : Finset I) (r : ℕ) (x : Word I) (i : I) (h : x i = false) :
    let j := jump (table J r x) (table J r (flip x i))
    value J r x + j ≤ value J r (flip x i) + 1 ∧ value J r (flip x i) + j ≤ value J r x + 1 := by
  obtain ⟨w,lo,hi⟩ := move J x i h
  have a := step r (ones x) _ _ lo hi
  rw [← w] at a
  exact a

private lemma path (J : Finset I) (r : ℕ) (x : Word I) (p : List I) :
    value J r x + changes (table J r) x p ≤ value J r (walk x p) + p.length ∧
    value J r (walk x p) + changes (table J r) x p ≤ value J r x + p.length := by
  induction p generalizing x with
  | nil => simp [changes]
  | cons i p ih =>
    specialize ih (flip x i)
    rw [walk_cons,changes,List.length_cons]
    cases h : x i with
    | false => have a := up J r x i h; dsimp only at a; omega
    | true =>
      have a := up J r (flip x i) i (by simp [flip,h])
      dsimp only at a
      rw [flip_twice,show jump (table J r (flip x i)) (table J r x) =
        jump (table J r x) (table J r (flip x i)) by simp [jump,eq_comm]] at a
      omega

/-- The parity obstruction holds for every marked set, and the endpoint
    correction is zero in even dimension. -/
theorem lower (J : Finset I) (r : ℕ) (size : Fintype.card I = 2*r ∨ Fintype.card I = 2*r+1)
    (x : Word I) (wt : ones x = r) :
    |2 * (red J x : ℤ) - J.card| ≤ (deficit (table J r) x : ℤ) + ((Fintype.card I - 2*r : ℕ) : ℤ) := by
  have ne : (orders I).Nonempty := ⟨univ.toList,mem_orders.mpr ⟨nodup_toList _,by simp⟩⟩
  obtain ⟨p,hp,best⟩ := exists_mem_eq_sup (orders I) ne (changes (table J r) x)
  have full := mem_orders.mp hp
  have e : walk x p = antipode x := full.ends x
  have ends := path J r x p
  rw [e,full.length] at ends
  have count : red J x + red J (antipode x) = J.card := by
    unfold red; rw [← sum_add_distrib]
    have bit (i : I) : (x i).toNat + (antipode x i).toNat = 1 := by
      unfold antipode; cases x i <;> rfl
    simp [bit]
  have other := ones_opposite x
  unfold value height at ends
  rw [wt] at ends
  unfold deficit W
  rw [best,abs_le]
  split_ifs at ends <;> omega

end
end GeodesicConsensus.MarkedParity
