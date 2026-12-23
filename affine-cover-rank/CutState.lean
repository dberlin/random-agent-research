import BadAnswers
import FirstSparse
import DenseFiberCharge
import FlatMatching

/-! Permanent exclusions along the path of a sum. A cut charges a column
only at its first sparse fiber. Once discarded, a piece need only satisfy
the good-column bound on the current slice, not on the entire cube. -/
namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {n s : ℕ}

structure CutState (Y : Finset (Cube n)) (K : Fin s → Space n) (a : Fin s → Cube n)
    (α budget : ℝ) (W : Space n) (z : Cube n) (I : Finset (Fin s)) (E : Finset (Cube n)) : Prop where
  saturated : ∀ x ∈ E, ∀ y, x+y ∈ perp W → y ∈ E
  excluded : ((Y ∩ E).card : ℝ) ≤ α * E.card
  small : ∀ i, i ∉ I → ∀ y, y+z ∈ perp W →
    ((cell (Y \ E) (perp (K i)) (y+a i)).card : ℝ) ≤ budget

variable {Y E : Finset (Cube n)} {K : Fin s → Space n} {a : Fin s → Cube n}
    {α budget : ℝ} {W J : Space n} {z b : Cube n} {I : Finset (Fin s)}

theorem cut_start (Y : Finset (Cube n)) (K : Fin s → Space n) (a : Fin s → Cube n)
    (α budget : ℝ) (I : Finset (Fin s)) (tiny : ∀ i, i ∉ I → (2:ℝ)^dim (perp (K i)) ≤ budget) :
    CutState Y K a α budget ⊥ 0 I ∅ := by
  refine ⟨by simp,by simp,fun i hi y _ => ?_⟩
  have sub : cell (Y \ ∅) (perp (K i)) (y+a i) ⊆ cell univ (perp (K i)) (y+a i) :=
    fun _ hx => mem_cell.mpr ⟨mem_univ _,(mem_cell.mp hx).2⟩
  have h := card_le_card sub
  rw [cell_all] at h
  exact (Nat.cast_le.mpr h).trans (by push_cast; exact tiny i hi)

lemma CutState.restrict (state : CutState Y K a α budget W z I E) (le : W ≤ J)
    (base : b+z ∈ perp W) : CutState Y K a α budget J b I E :=
  ⟨fun x hx y he => state.saturated x hx y (perp_anti le he),state.excluded,
   fun i hi y hy => state.small i hi y (plus_mem (perp_anti le hy) base)⟩

/-- A cut at the current normal space. Its output is valid uniformly on
all further subslices, even if later steps do not charge any dimensions. -/
theorem CutState.cut (state : CutState Y K a α budget W z I E) (ha : 0 < α) :
    ∃ (R : Finset (Fin s)) (F : Finset (Cube n)), R ⊆ I ∧ E ⊆ F ∧
      CutState Y K a α budget W z R F ∧
      ∀ i ∈ R, α * (2:ℝ)^(dim (perp W) - dim (perp W ⊓ perp (K i))) * budget ≤
        (cell Y (perp (W ⊓ K i)) (z+a i)).card := by
  classical
  obtain ⟨F,sub,sat,loss,dense⟩ := first_sparse Y E (perp W) α state.saturated state.excluded
  let ok (i : Fin s) := α * (2:ℝ)^(dim (perp W) - dim (perp W ⊓ perp (K i))) * budget ≤
    (cell Y (perp (W ⊓ K i)) (z+a i)).card
  refine ⟨I.filter ok,F,filter_subset _ _,sub,⟨sat,loss,?_⟩,fun i hi => (mem_filter.mp hi).2⟩
  intro i hi y hy
  by_cases old : i ∈ I
  · have small := lt_of_not_ge (show ¬ok i from fun ho => hi (mem_filter.mpr ⟨old,ho⟩))
    have agree : (y+a i)+(z+a i) ∈ perp (W ⊓ K i) := by
      rw [add_add_add_comm,add_self_cube,add_zero]
      exact perp_anti inf_le_left hy
    have h := dense_fiber_charge Y F (perp W) (perp (K i)) (y+a i) α dense
    rw [← perp_inf,cell_eq Y agree] at h
    exact le_of_mul_le_mul_left (h.trans small.le) (by positivity)
  · apply le_trans _ (state.small i old y hy)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨h1,h2⟩ := mem_cell.mp hx
    exact mem_cell.mpr ⟨sdiff_subset_sdiff Subset.rfl sub h1,h2⟩

end
end AffineCoverRank.Flats
