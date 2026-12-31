module

public import BasisTest

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.RowBasis.Build
open RecoveryBound Signal ParityPrice ParityPrice.Tariff LocalRead
open scoped Classical
variable {N : ℕ}

/-- Current minimum starts at the coordinate row. A tie keeps the incumbent. -/
def improve {m : ℕ} (W : Tariff.Bits m → ℕ) (i : Fin m) :
    List (Tariff.Bits m) → Tariff.Bits m
  | [] => pureRow i
  | u::l =>
    let a := improve W i l
    if accepts i u ∧ W u < W a then u else a

lemma improve_spec {m : ℕ} (W : Tariff.Bits m → ℕ) (i : Fin m) (l : List (Tariff.Bits m)) :
    accepts i (improve W i l) ∧ ∀ u ∈ l, accepts i u → W (improve W i l) ≤ W u := by
  induction l with
  | nil =>
    rw [improve]
    refine ⟨⟨by simp [pureRow],fun j h => ?_⟩,by simp⟩
    exact decide_eq_false (show i ≠ j from fun he => h.ne (congrArg Fin.val he.symm))
  | cons a l ih =>
    simp only [improve]
    split
    · rename_i h
      refine ⟨h.1,fun u hu g => ?_⟩
      rcases List.mem_cons.mp hu with rfl|hu
      · exact le_rfl
      exact h.2.le.trans (ih.2 _ hu g)
    · rename_i h
      refine ⟨ih.1,fun u hu g => ?_⟩
      rcases List.mem_cons.mp hu with rfl|hu
      · exact le_of_not_gt fun e => h ⟨g,e⟩
      exact ih.2 _ hu g

abbrev Matrix (N : ℕ) := Vector (Address N) (labels N)

def selectRow (N : ℕ) (W : Vector ℕ (2^labels N)) (i : Fin (labels N)) : Address N :=
  if used N i.val then improve (load W) i (scan (labels N)) else pureRow i

def generate (N : ℕ) : Matrix N :=
  let W := store (weights N (PrefixRank.Borrow.generateColumns N).1)
  Vector.ofFn (selectRow N W)

lemma row_eq (i : Fin (labels N)) : (generate N)[i.val] =
    if used N i.val then improve (bank N) i (scan (labels N)) else pureRow i := by
  change (Vector.ofFn (selectRow N (store (bank N))))[i.val] = _
  rw [Vector.getElem_ofFn,selectRow,load_store]

lemma triangular (i : Fin (labels N)) : Leading (N:=N) i.val (decode (generate N)[i.val]) := by
  rw [row_eq]
  split
  · exact (accepts_iff _ _).mp (improve_spec _ _ _).1
  rw [pure_eq]
  exact fun _ _ => rfl

lemma minimum (v : Valid N) (l : List ℕ) (r : inputs N l < 2^labels N) :
    (active N (decode (generate N)[(⟨target l,index_lt r⟩ : Fin (labels N)).val])).card = price v l := by
  let i : Fin (labels N) := ⟨target l,index_lt r⟩
  change (active N (decode (generate N)[i.val])).card = _
  have le := local_lower v r ((leading_iff (N:=N) (l:=l) _).mp (triangular i))
  apply Nat.le_antisymm _ le
  obtain ⟨g,h,e⟩ := local_exact v r
  have ok : accepts i (encode g) := (accepts_iff i _).mpr (by
    rw [roundtrip]; exact (leading_iff (l:=l) _).mpr h)
  have cmp := (improve_spec (bank N) i (scan _)).2 _ (in_scan _) ok
  rw [bank_eq,bank_eq,roundtrip,e] at cmp
  rw [row_eq,ite_eq_left ((used_iff N i.val).mpr ⟨l,r,rfl⟩)]
  exact cmp

def rows (v : Valid N) : Rows v where
  row i := decode (generate N)[i.val]
  leading := triangular
  minimum := minimum v
  unused i h := by
    have no : ¬used N i.val := by
      intro yes
      obtain ⟨l,r,e⟩ := (used_iff N i.val).mp yes
      exact h l r e
    rw [row_eq,ite_eq_right no,pure_eq]

end PartialComposition.Secret.Linear.RowBasis.Build
