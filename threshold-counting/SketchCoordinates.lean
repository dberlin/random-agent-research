module

public import SketchElim

@[expose] public section

namespace ThresholdCounting.Sketch.Coordinates
open Finset

variable {n : ℕ} (B : List (Row n))

def pivot (j : Fin B.length) := (B.get j).1

def selector (i : Fin n) : Option (Fin B.length) :=
  (List.finRange B.length).find? fun j => decide (pivot B j = i)

def insertBits (a : Fin B.length → Bool) (i : Fin n) : Bool :=
  (selector B i).elim false a

def answers (x : Fin n → Bool) (j : Fin B.length) : Bool :=
  decide (dotZ (B.get j).2 x = 1)

theorem pivot_injective (hB : Reduced B) : Function.Injective (pivot B) := by
  intro j k e
  let castIndex (j : Fin B.length) : Fin (B.map Prod.fst).length := ⟨j.val, by simp⟩
  have eq : (B.map Prod.fst).get (castIndex j) = (B.map Prod.fst).get (castIndex k) := by
    simpa [castIndex, List.get_eq_getElem, pivot] using e
  have hv := congrArg Fin.val (hB.1.get_inj_iff.mp eq)
  exact Fin.ext hv

theorem selected {i : Fin n} {j : Fin B.length} (h : selector B i = some j) :
    pivot B j = i := by
  unfold selector at h
  have hs := List.find?_some h
  exact of_decide_eq_true hs

theorem selector_pivot (hB : Reduced B) (j : Fin B.length) :
    selector B (pivot B j) = some j := by
  cases h : selector B (pivot B j) with
  | none =>
    unfold selector at h
    have := List.find?_eq_none.mp h j (List.mem_finRange j)
    simp at this
  | some k => rw [pivot_injective B hB (selected B h)]

theorem insert_pivot (hB : Reduced B) (a : Fin B.length → Bool) (j : Fin B.length) :
    insertBits B a (pivot B j) = a j := by rw [insertBits, selector_pivot B hB]; rfl

theorem insert_nonpivot (a : Fin B.length → Bool) (i : Fin n) (hi : i ∉ B.map Prod.fst) :
    insertBits B a i = false := by
  unfold insertBits
  cases h : selector B i with
  | none => rfl
  | some j => exact (hi (List.mem_map.mpr ⟨_, B.get_mem j, selected B h⟩)).elim

theorem insert_eq_place (hB : Reduced B) (ans : (Fin n → Bool) → ZMod 2) :
    insertBits B (fun j => decide (ans (B.get j).2 = 1)) = place B ans := by
  funext i
  by_cases hi : i ∈ B.map Prod.fst
  · obtain ⟨pr, hp, rfl⟩ := List.mem_map.mp hi
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
    exact (insert_pivot B hB _ j).trans (hB.place_pivot ans _ (B.get_mem j)).symm
  · rw [insert_nonpivot B _ i hi]
    cases h : place B ans i with
    | false => rfl
    | true => exact (hi (place_supported B ans i h)).elim

def decoder {α : Type} (f : (Fin n → Bool) → α) (a : Fin B.length → Bool) := f (insertBits B a)

theorem decoder_answers {α : Type} (f : (Fin n → Bool) → α) (hB : Reduced B)
    (hk : ∀ z, Ker B z → ∀ x, f (sh x z) = f x) (x : Fin n → Bool) :
    decoder B f (answers B x) = f x := by
  unfold decoder answers
  rw [insert_eq_place B hB (fun r => dotZ r x)]
  exact decode f hB hk x

/-- Both local scopes and parity masks use the same inverse image. -/
def restrictScope (s : Finset (Fin n)) : Finset (Fin B.length) :=
  univ.filter fun j => pivot B j ∈ s

theorem mem_scope (s : Finset (Fin n)) (j : Fin B.length) :
    j ∈ restrictScope B s ↔ pivot B j ∈ s := by simp [restrictScope]

theorem scope_bound (hB : Reduced B) (s : Finset (Fin n)) :
    (restrictScope B s).card ≤ s.card :=
  card_le_card_of_injOn (pivot B) (fun j hj => (mem_scope B s j).mp hj)
    (pivot_injective B hB).injOn

theorem local_table {α : Type} (s : Finset (Fin n)) (f : (Fin n → Bool) → α)
    (hf : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) (a b : Fin B.length → Bool)
    (hab : ∀ j ∈ restrictScope B s, a j = b j) : decoder B f a = decoder B f b := by
  apply hf
  intro i hi
  unfold insertBits
  cases h : selector B i with
  | none => rfl
  | some j => exact hab j ((mem_scope B s j).mpr ((selected B h).symm ▸ hi))

theorem unary_table {α : Type} (i : Fin n) (t : Bool → α) (a : Fin B.length → Bool) :
    decoder B (fun x => t (x i)) a = (selector B i).elim (t false) (fun j => t (a j)) := by
  simp only [decoder, insertBits]
  cases selector B i <;> rfl

theorem mask_value (hB : Reduced B) (s : Finset (Fin n)) (a : Fin B.length → Bool) :
    (∏ j ∈ restrictScope B s, if a j then (-1 : ℤ) else 1) =
      ∏ i ∈ s, if insertBits B a i then (-1 : ℤ) else 1 := by
  have sub : (restrictScope B s).image (pivot B) ⊆ s := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact (mem_scope B s j).mp hj
  rw [← prod_subset sub, prod_image (pivot_injective B hB).injOn]
  · simp only [insert_pivot B hB]
  · intro i hi hn
    have h : i ∉ B.map Prod.fst := by
      intro hm
      obtain ⟨pr, hp, rfl⟩ := List.mem_map.mp hm
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
      exact hn (mem_image.mpr ⟨j, (mem_scope B s j).mpr hi, rfl⟩)
    simp [insert_nonpivot B a i h]

/-- Keep the same row index set, including any chosen subset of nonexempt rows. -/
theorem mask_read {ι : Type} (rows : Finset ι) (m : ι → Finset (Fin n)) (j : Fin B.length) :
    rows.filter (fun r => j ∈ restrictScope B (m r)) =
      rows.filter (fun r => pivot B j ∈ m r) := by
  ext r
  simp only [mem_filter, mem_scope]

abbrev Powers (k : ℕ) := List (Fin k × ℕ)

def restrictPowers (p : Powers n) : Powers B.length :=
  p.filterMap fun q => (selector B q.1).map fun j => (j, q.2)

def pinnedFactor (letter : Bool → ℤ) (p : Powers n) : ℤ :=
  (p.map fun q => (selector B q.1).elim (letter false ^ q.2) (fun _ => (1 : ℤ))).prod

def productValue {k : ℕ} (letter : Bool → ℤ) (p : Powers k) (x : Fin k → Bool) : ℤ :=
  (p.map fun q => letter (x q.1) ^ q.2).prod

theorem product_value (letter : Bool → ℤ) (p : Powers n) (a : Fin B.length → Bool) :
    pinnedFactor B letter p * productValue letter (restrictPowers B p) a =
      productValue letter p (insertBits B a) := by
  induction p with
  | nil => simp [pinnedFactor, productValue, restrictPowers]
  | cons q p ih =>
    unfold pinnedFactor productValue restrictPowers at *
    cases h : selector B q.1 <;>
      simp only [List.filterMap_cons, List.map_cons, List.prod_cons, insertBits, h,
        Option.map_none, Option.map_some, Option.elim_none, Option.elim_some, one_mul] at *
    · rw [mul_assoc, ih]
    · rw [mul_left_comm, ih]

theorem degree_bound (p : Powers n) :
    ((restrictPowers B p).map Prod.snd).sum ≤ (p.map Prod.snd).sum := by
  induction p with
  | nil => simp [restrictPowers]
  | cons q p ih =>
    unfold restrictPowers at *
    cases h : selector B q.1 <;> simp [h] <;> omega

/-- Transport any row format with its evaluation law, preserving the ordered list of
values (so also any comparison applied to those values). -/
theorem restrict_rows {α β γ : Type} (restrict : α → β) (rows : List α)
    (eval : α → (Fin n → Bool) → γ) (eval' : β → (Fin B.length → Bool) → γ)
    (he : ∀ r a, eval' (restrict r) a = eval r (insertBits B a)) (a : Fin B.length → Bool) :
    (rows.map restrict).length = rows.length ∧
      (rows.map restrict).map (fun r => eval' r a) =
        rows.map (fun r => eval r (insertBits B a)) := by
  simp [List.map_map, Function.comp_def, he]

#print axioms insert_pivot
#print axioms insert_nonpivot
#print axioms insert_eq_place
#print axioms decoder_answers
#print axioms scope_bound
#print axioms local_table
#print axioms unary_table
#print axioms mask_value
#print axioms mask_read
#print axioms product_value
#print axioms degree_bound
#print axioms restrict_rows

end ThresholdCounting.Sketch.Coordinates
