module

public import TwoListGuardFeasible

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Layout
open Classical Finset Rectangular

variable {I J D : Type} {X : I → Type} {a b c o : I}
  [Fintype I] [Nonempty I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
  [Fintype D] [Fintype J] [Nonempty J] (M : Layout X J D a b c o)

/-- Output coordinates needed for the feasibility obstruction, not for extension. -/
def addresses : Finset (X o) :=
  insert M.baseline ((univ.filter fun z => z ∉ Set.range M.key).image M.label)

/-- Both comparisons use the actual layout that forces extension. The rank box
is fixed before the field, the coefficients and the choice of partitions. -/
def Comparison (t : ℕ) : Prop :=
  ∃ S H : ∀ i, Finset (X i),
    (S o).card ≤ Fintype.card J * t + 1 ∧ H o = M.addresses ∧
    (∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ o → (H i).card = 1) ∧
    ∀ (F : Type) [Field F],
      (∀ α : J → F, α ≠ 0 →
        let T := fun x => ∑ j, α j * M.data F j x
        let r := t + (if (∑ j, α j) = 0 then 0 else 1)
        let exactOn := fun (R : Set (Pattern I)) (hr : R.Nonempty) =>
          rank hr T = r ∧ rank hr (Rect.keep S T) = r
        (∀ (R : Set (Pattern I)) (hr : R.Nonempty), (∀ p ∈ R, 1 < p.parts.card) →
          Slice R b → Slice R c → exactOn R hr) ∧
        ∃ hr, exactOn (Set.range (patterns M.second)) hr) ∧
      ∀ j, (Rectangular.Realizes (M.data F j) (patterns (pair X M.ab)) ↔
        Rectangular.Realizes (Rect.keep H (M.data F j)) (patterns (pair X M.ab))) ∧
        (Rectangular.Realizes (M.data F j) (patterns M.second) ↔
        Rectangular.Realizes (Rect.keep H (M.data F j)) (patterns M.second))

theorem comparison {t : ℕ} (W : M.Reserve (Fin t)) (hy : 2 ≤ Fintype.card (X b)) :
    M.Comparison t := by
  let A := fun i => if i = a ∨ i = b ∨ i = c then (univ : Finset (X i))
    else {Classical.arbitrary (X i)}
  let H := Function.update A o M.addresses
  have ho : H o = M.addresses := Function.update_self ..
  have ha : H a = univ := by simp [H,M.ao,A]
  have hb : H b = univ := by simp [H,M.bo,A]
  have hc : H c = univ := by simp [H,M.co,A]
  have base : M.baseline ∈ H o := by rw [ho]; exact mem_insert_self ..
  have pop (i) : (H i).Nonempty := by
    by_cases h : i = o
    · subst i; exact ⟨_,base⟩
    rw [show H i = A i from Function.update_of_ne h ..]
    unfold A
    split
    · exact univ_nonempty
    · exact singleton_nonempty _
  refine ⟨W.box,H,by simpa only [Fintype.card_fin] using W.size,ho,?_,fun F _ => ⟨?_,?_⟩⟩
  · intro i ia ib ic io
    simp [H,io,A,ia,ib,ic]
  · intro α hα T r exactOn
    have nz : ∃ j, α j ≠ 0 := Function.ne_iff.mp hα
    constructor
    · intro R hr hp y z
      simpa only [Fintype.card_fin] using W.ranks hr hp y z α nz
    · simpa only [Fintype.card_fin] using M.second_types W hy α nz
  · intro j
    apply M.feasibility j H pop (by simp [ha]) (by simp [hb]) (by simp [hc]) base
    intro z hz
    rw [ho]
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hz⟩))

#check comparison
#print axioms comparison
end SliceCore.Block.Joint.TwoList.Layout
