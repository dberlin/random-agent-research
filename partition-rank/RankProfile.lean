module

public import RankMinors

@[expose] public section
noncomputable section
namespace PartitionRank.Chart
open Classical Finset Matrix

variable {I X Y J F : Type*} [Field F]

/-- Lexicographic maximization over a possibly infinite set of solutions.
The conclusion is formulated for every partial solution agreeing up to the
current stage. -/
theorem maximize [LinearOrder I] (s : Finset I) (a : Y) (f : I → Y → ℕ)
    (b : I → ℕ) (le : ∀ i y, f i y ≤ b i) (good : Y → Prop) (ha : good a) :
    ∃ y, good y ∧ ∀ i ∈ s, ∀ z, good z → (∀ j ∈ s, j < i → f j y = f j z) →
      f i z ≤ f i y := by
  induction s using Finset.strongInductionOn generalizing a good with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let i := s.min' h
      have hi : i ∈ s := min'_mem s h
      let P (n : ℕ) := ∃ z, good z ∧ f i z = n
      have hp : P (f i a) := ⟨a,ha,rfl⟩
      obtain ⟨w,hw,eq⟩ := Nat.findGreatest_spec (le i a) hp
      have max (z : Y) (hz : good z) : f i z ≤ f i w := by
        rw [eq]; exact Nat.le_findGreatest (le i z) (show P (f i z) from ⟨z,hz,rfl⟩)
      obtain ⟨y,⟨hy,e⟩,best⟩ := ih (s.erase i) (erase_ssubset hi) w
        (fun z => good z ∧ f i z = f i w) ⟨hw,rfl⟩
      refine ⟨y,hy,?_⟩
      intro j hj z hz earlier
      by_cases ne : j = i
      · rw [ne,e]; exact max z hz
      · have lt : i < j := lt_of_le_of_ne (Finset.min'_le s j hj) (Ne.symm ne)
        exact best j (mem_erase.mpr ⟨ne,hj⟩) z ⟨hz,(earlier i hi lt).symm.trans e⟩
          (fun l hl => earlier l (mem_erase.mp hl).2)
    · exact ⟨a,ha,fun i hi => (h ⟨i,hi⟩).elim⟩

variable [Fintype J]

theorem row_bound (M : J → X → F) (A : Set X) : Rectangle M Set.univ A (Fintype.card J) := by
  have cost (s : Finset J) : Outer (fun i x => if i ∈ s then M i x else 0) s.card := by
    induction s using Finset.induction_on with
    | empty => simp; exact Outer.zero
    | insert j s hj ih =>
      have eq : (fun i x => if i ∈ insert j s then M i x else 0) =
          (fun i x => if i ∈ s then M i x else 0) +
            (fun i x => (if i = j then (1:F) else 0) * M j x) := by
        funext i x
        by_cases ne : i = j <;> simp [ne,hj]
      rw [eq,card_insert_of_notMem hj]
      exact ih.add (Outer.term (fun i => if i = j then 1 else 0) (M j))
  exact ⟨_,cost univ,by simp⟩

def width (M : J → X → F) (A : Set X) := Nat.find (show ∃ n, Rectangle M Set.univ A n from
  ⟨_,row_bound M A⟩)

theorem width_spec (M : J → X → F) (A : Set X) : Rectangle M Set.univ A (width M A) :=
  Nat.find_spec _

theorem width_bound (M : J → X → F) (A : Set X) : width M A ≤ Fintype.card J :=
  Nat.find_min' _ (row_bound M A)

theorem minor (M : J → X → F) (A : Set X) :
    ∃ (u : Fin (width M A) → J) (v : Fin (width M A) → X),
      (∀ i, v i ∈ A) ∧ (Matrix.of fun i j => M (u i) (v j)).det ≠ 0 := by
  generalize hw : width M A = n
  cases n with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp⟩
  | succ n =>
    have h : ¬ Rectangle M Set.univ A n := by
      intro hr
      have hn : width M A ≤ n := Nat.find_min' _ hr
      omega
    obtain ⟨u,v,_,hv,det⟩ := Minors.exists_minor M _ _ n h
    exact ⟨u,v,hv,det⟩

omit [Fintype J] in
theorem lower {M : J → X → F} {A : Set X} {m n : ℕ}
    (h : Rectangle M Set.univ A m) (u : Fin n → J) (v : Fin n → X)
    (hv : ∀ i, v i ∈ A) (det : (Matrix.of fun i j => M (u i) (v j)).det ≠ 0) : n ≤ m := by
  have le := h.rank_le u v (fun _ => Set.mem_univ _) hv
  let P := Matrix.of fun i j => M (u i) (v j)
  have h := (Matrix.rank_mul_le_left P P⁻¹).trans le
  rwa [Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr det),Matrix.rank_one,Fintype.card_fin] at h

end PartitionRank.Chart
end
