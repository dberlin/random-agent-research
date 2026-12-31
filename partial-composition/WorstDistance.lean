module

public import WorstLabels

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open Finset ParityPrice
open scoped Classical
variable {N : ℕ} {X : Board N}

def support (X : Board N) (g : Mask (labels N)) :=
  univ.filter fun j : Group N => g.val (read X (fun i => decide (i = j))).val = -1

private lemma unchanged (g : Mask (labels N)) (S : Finset (Group N))
    (avoid : ∀ j ∈ support X g, j ∉ S) :
    g.val (read X (fun i => decide (i ∈ S))).val = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    have e : (read X (fun _ => false)).val = 0 := by
      simpa using read_add X (fun _ => false) (fun _ => false)
    simp [e,g.zero]
  | @insert j S hj ih =>
    have e : (fun i => decide (i ∈ insert j S)) =
        fun i => decide (i = j) ^^ decide (i ∈ S) := by
      funext i
      by_cases h : i = j
      · simp [h,hj]
      simp [h]
    have no : g.val (read X (fun i => decide (i = j))).val ≠ -1 := fun h =>
      avoid j (mem_filter.mpr ⟨mem_univ _,h⟩) (mem_insert_self j S)
    rw [e,read_add,g.add,g.sign _ no,one_mul]
    exact ih fun i hi m => avoid i hi (mem_insert_of_mem m)

/-- Every nontrivial mask in the physical coordinate system, not just
    the individually designated rows, has the promised minimum weight. -/
theorem distance (h : Separated X) (g : Mask (labels N)) (nontrivial : ∃ x, g.val x ≠ 1) :
    4*groups N/11+1 ≤ (support X g).card := by
  by_contra! short
  have pos : 0 < groups N := by unfold groups; positivity
  obtain ⟨x,hx⟩ := nontrivial
  obtain ⟨z,hz,pins⟩ := pinned h (J:=support X g) (by omega) (encode N x) (by
    intro i hi
    have := card_le_card hi
    have := h.lower i
    omega)
  have read_eq : read X z = Fin.ofNat _ x := by
    apply (rowEquiv N).injective
    rw [read,Equiv.apply_symm_apply]
    exact hz
  let S := univ.filter fun i => z i = true
  have avoid : ∀ j ∈ support X g, j ∉ S := fun j hj => by simp [S,pins j hj]
  have eq : (fun i => decide (i ∈ S)) = z := by funext i; simp [S]
  have u := unchanged g S avoid
  rw [eq,read_eq,Fin.val_ofNat,g.trunc] at u
  exact hx u

end PartialComposition.Secret.Linear.Worst
