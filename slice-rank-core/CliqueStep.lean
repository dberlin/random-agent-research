module

public import CliqueGap

@[expose] public section
namespace SliceCore.Block.JointKernel.Clique
open Finset Finset.Colex
open scoped FinsetFamily

private theorem cone_card {B : Family} {v : ℕ} (fresh : ∀ s ∈ B, v ∉ s) :
    #(B.image (insert v)) = #B := by
  apply card_image_of_injOn
  intro x hx y hy e
  simpa only [erase_insert (fresh x hx), erase_insert (fresh y hy)] using
    congrArg (fun s : Finset ℕ => s.erase v) e

/-- Add a new vertex to the first `r` sets one level down. The old sets
which extend to cliques are precisely the intersection of two nested families. -/
theorem step {t : ℕ} (ht : 0 < t) (h r : ℕ) :
    count (t+1) h + min h (count t r) ≤ count (t+1) (h+r) := by
  let A := first (t+1) h
  let B := first t r
  let D := A ∩ cliques t B
  obtain ⟨a,ha⟩ := first_spec (Nat.succ_pos t) h
  obtain ⟨b,hb⟩ := first_spec ht r
  have dc : #D = min h (count t r) := by
    unfold count
    rcases a.total (initial_cliques ht b) with ab | ba
    · rw [show D = A from inter_eq_left.mpr ab, min_eq_left (ha.ge.trans (card_le_card ab))]
      exact ha
    rw [show D = cliques t B from inter_eq_right.mpr ba,
      min_eq_right ((card_le_card ba).trans ha.le)]
  obtain ⟨v,hv⟩ := ((cliques (t+1) A ∪ A ∪ B).biUnion id).exists_nat_subset_range
  have fresh : ∀ s ∈ cliques (t+1) A ∪ A ∪ B, v ∉ s := fun _ hs hi =>
    (Nat.lt_irrefl _) (mem_range.mp (hv (subset_biUnion_of_mem id hs hi)))
  have disj : Disjoint (cliques (t+1) A) (D.image (insert v)) := by
    apply disjoint_left.mpr
    intro s hs hs'
    obtain ⟨u,_,rfl⟩ := mem_image.mp hs'
    exact fresh _ (mem_union_left _ (mem_union_left _ hs)) (mem_insert_self _ _)
  let E := A ∪ B.image (insert v)
  have size : #E ≤ h+r := (card_union_le _ _).trans
    (Nat.add_le_add ha.le (card_image_le.trans hb.le))
  have sub : cliques (t+1) A ∪ D.image (insert v) ⊆ cliques (t+1) E := by
    intro s hs
    rcases mem_union.mp hs with old | cone
    · obtain ⟨sz,faces⟩ := (mem_cliques (Nat.succ_pos t)).mp old
      exact (mem_cliques (Nat.succ_pos t)).mpr ⟨sz, fun i hi => mem_union_left _ (faces i hi)⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp cone
    obtain ⟨ua,ub⟩ := mem_inter.mp hu
    have nu := fresh u (mem_union_left _ (mem_union_right _ ua))
    refine (mem_cliques (Nat.succ_pos t)).mpr ⟨by rw [card_insert_of_notMem nu, a.1 ua], ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | iu
    · rw [erase_insert nu]
      exact mem_union_left _ ua
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem iu nu).symm]
    exact mem_union_right _ (mem_image_of_mem _ (((mem_cliques ht).mp ub).2 _ iu))
  have le := (card_le_card sub).trans (clique_bound (Nat.succ_pos t) size)
  rw [card_union_of_disjoint disj, cone_card (fun _ hs => fresh _ (mem_union_left _
    (mem_union_right _ (mem_inter.mp hs).1))), dc] at le
  exact le

theorem step_one (h : ℕ) {r : ℕ} (hr : 0 < r) :
    count 1 h + h ≤ count 1 (h+r) := by
  have eq (n : ℕ) : count 1 n = n.choose 2 := by
    simpa only [Nat.choose_one_right] using count_choose (by decide : 0 < 1) n
  apply le_trans _ (count_mono (by decide : 0 < 1) (show h+1 ≤ h+r by omega))
  rw [eq, eq, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

#check step
#print axioms step
#check step_one
#print axioms step_one
end SliceCore.Block.JointKernel.Clique
