module

public import RankCoefficient
public import RankRecover

@[expose] public section
noncomputable section
namespace PartitionRank.Cube
open Classical Finset

variable {I F R : Type*} [DecidableEq I] [Field F] [CommRing R]

def diff : List I → (Finset I → R) → Finset I → R
  | [], f, B => f B
  | i :: s, f, B => diff s f (insert i B) - diff s f B

theorem add (s : List I) (f g : Finset I → R) (B : Finset I) :
    diff s (fun t => f t + g t) B = diff s f B + diff s g B := by
  induction s generalizing B with
  | nil => rfl
  | cons i s ih => simp only [diff,ih]; ring

theorem constant (s : List I) (a : R) (B : Finset I) :
    diff s (fun _ => a) B = if s = [] then a else 0 := by
  cases s with
  | nil => rfl
  | cons i s =>
    have aux (s : List I) (B C : Finset I) : diff s (fun _ => a) B = diff s (fun _ => a) C := by
      induction s generalizing B C with
      | nil => rfl
      | cons j t ih => rw [diff,diff,ih _ C,ih B C,ih (insert j C) C]
    rw [diff,aux s (insert i B) B]; simp

theorem scale (s : List I) (a : R) (f : Finset I → R) (B : Finset I) :
    diff s (fun t => a * f t) B = a * diff s f B := by
  induction s generalizing B with
  | nil => rfl
  | cons i s ih => simp only [diff,ih,mul_sub]

def force (i : I) (f : Finset I → R) (B : Finset I) := if i ∈ B then f B else 0

theorem absent (s : List I) (f : Finset I → R) (B : Finset I) {i : I} (hi : i ∉ s) :
    diff s (force i f) B = if i ∈ B then diff s f B else 0 := by
  induction s generalizing B with
  | nil => rfl
  | cons j s ih =>
    obtain ⟨ne,h⟩ := not_or.mp (mt List.mem_cons.mpr hi)
    by_cases e : i ∈ B <;> simp [diff,ih _ h,ne,e]

theorem present (s : List I) (hs : s.Nodup) (f : Finset I → R) (B : Finset I)
    {i : I} (hi : i ∈ s) (hb : i ∉ B) : diff s (force i f) B = diff (s.erase i) f (insert i B) := by
  induction s generalizing B with
  | nil => simp at hi
  | cons j s ih =>
    obtain ⟨hj,hs⟩ := List.nodup_cons.mp hs
    by_cases he : j = i
    · subst j; simp [diff,absent s f _ hj,hb]
    · have mem := (List.mem_cons.mp hi).resolve_left (Ne.symm he)
      rw [diff,ih hs _ mem (by simp [Ne.symm he,hb]),ih hs _ mem hb,List.erase_cons_tail (by simpa using he : ¬ (j == i) = true),diff,
        insert_comm i j]

/-- Repeated differences cost one sum of `2^h` matrices. -/
theorem rank {J L : Type*} (s : List I) (B : Finset I) (f : Finset I → J → L → F)
    (m : ℕ) (bound : ∀ t, Outer (f t) m) :
    Outer (fun i j => diff s (fun t => f t i j) B) (2^s.length * m) := by
  induction s generalizing B with
  | nil => simp only [diff,List.length_nil,pow_zero,one_mul]; exact bound _
  | cons i s ih =>
    have h := (ih (insert i B)).add ((ih B).scale (-1))
    simp only [diff,List.length_cons,pow_succ,show ∀ a : ℕ, a * 2 * m = a*m+a*m by
      intro a; ring,sub_eq_add_neg]
    simpa only [neg_one_mul,Pi.add_def] using h

end PartitionRank.Cube
end
