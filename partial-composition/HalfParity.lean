module
public import HalfBasis
public import HalfMask
public import HalfFree
public import HalfSeed

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset Unbounded
open scoped Classical
noncomputable section

/-- The difference of the two completions has just one active column.
    Changes off the support do not affect the product. -/
private theorem active_toggle {N : ℕ} (g : Mask (labels N)) (i : Group N)
    (hi : i ∈ active N g) (x y : Group N → Bool)
    (hx : (reader N x).val < 2) (hy : (reader N y).val < 2)
    (flip : x i = !(y i)) (same : ∀ j ∈ active N g, j ≠ i → x j = y j) :
    decide ((reader N x).val = 1) = !decide ((reader N y).val = 1) := by
  have neg : g.val (reader N (fun j => x j ^^ y j)).val = -1 := by
    rw [column_product, prod_eq_single_of_mem i (mem_univ _)]
    · cases h : y i <;> simp [flip, h, (mem_filter.mp hi).2]
    · intro j hj ne
      by_cases on : g.val (column N j) = -1
      · simp [same j (mem_filter.mpr ⟨hj,on⟩) ne]
      · simp [g.sign _ on]
  have diff : (reader N x).val ≠ (reader N y).val := by
    intro eq
    norm_num [reader_add,eq,g.zero] at neg
  by_cases h : (reader N x).val = 1
  · simp [h, show (reader N y).val = 0 by omega]
  · simp [h, show (reader N y).val = 1 by omega]

/-- Restrict the singleton rails to a parity cube on half of the groups. -/
theorem parity_seed {N : ℕ} (large : 16 ≤ depth N) (v : Valid N) (t : ℕ) :
    ∃ (D J : Finset (Group N)) (c : Cube ↥J → Bool) (f : Promise (Cube (Group N × Bool))),
      J ⊆ D ∧ 2 * J.card = groups N ∧ Nonempty (Rails v [t] f) ∧
      (∀ (y : Cube ↥J) (i : ↥J), c (fun j => if j = i then !(y j) else y j) = !(c y)) ∧
      ∀ y : Cube ↥J, f (sheet D (fun j => if h : j ∈ J then y ⟨j,h⟩ else false)) = some (c y) := by
  obtain ⟨g,neg,big,small⟩ := half_mask large
  obtain ⟨D,sub,extend,unique⟩ := information_set (active N g) (free_flip large g neg small)
  obtain ⟨f,rails,label⟩ := sheet_seed large v t D unique
  obtain ⟨k,hk⟩ := dvd_trans (by decide : 2 ∣ 8) (group_bound large).2.2
  obtain ⟨J,inside,size⟩ := exists_subset_card_eq (show k ≤ (active N g).card by omega)
  let pad (y : Cube ↥J) (j : Group N) := if h : j ∈ J then y ⟨j,h⟩ else false
  choose z low agree using fun y => extend (pad y)
  refine ⟨D,J,fun y => decide ((reader N (z y)).val = 1),f,inside.trans sub,
    by rw [size,hk],rails,?_,?_⟩
  · intro y i
    apply active_toggle g i.val (inside i.property) _ _ (low _) (low _)
    · simp [agree _ _ (sub (inside i.property)),pad,i.property]
    · intro j hj ne
      rw [agree _ j (sub hj),agree _ j (sub hj)]
      by_cases h : j ∈ J
      · have dif : (⟨j,h⟩ : ↥J) ≠ i := fun e => ne (congrArg Subtype.val e)
        simp [pad,h,dif]
      · simp [pad,h]
  · intro y
    have eq : sheet D (pad y) = sheet D (z y) := by
      funext ⟨j,b⟩
      by_cases hj : j ∈ D
      · simp [sheet,hj,agree y j hj]
      · simp [sheet,hj]
    exact (congrArg f eq).trans (label _ (low y))

#check parity_seed
#print axioms parity_seed
end
end PartialComposition.Secret.Linear.ParityPrice
