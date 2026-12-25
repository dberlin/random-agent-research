module
public import ParityStage

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

private def Free (D : Finset (Group N)) : Prop :=
  ∀ j ∈ D, ∃ z : Group N → Bool, (reader N z).val < 2 ∧ ∀ i ∈ D, z i = decide (i = j)

private theorem add_small {x y : Group N → Bool} (hx : (reader N x).val < 2)
    (hy : (reader N y).val < 2) : (reader N (fun i => x i ^^ y i)).val < 2 := by
  rw [reader_add]
  exact Nat.xor_lt_two_pow (show (reader N x).val < 2^1 from hx) hy

private theorem extend_free {D : Finset (Group N)} (free : Free (N:=N) D)
    (j : Group N) (w : Group N → Bool) (hw : (reader N w).val < 2)
    (zero : ∀ i ∈ D, w i = false) (one : w j = true) : Free (N:=N) (insert j D) := by
  intro k hk
  rcases mem_insert.mp hk with rfl | hk
  · refine ⟨w, hw, fun i hi => ?_⟩
    by_cases e : i = k
    · simp [e,one]
    · simp [e,zero i ((mem_insert.mp hi).resolve_left e)]
  obtain ⟨z,hz,eq⟩ := free k hk
  have ne : j ≠ k := fun e => Bool.false_ne_true ((zero j (e.symm ▸ hk)).symm.trans one)
  cases h : z j with
  | false =>
    refine ⟨z,hz,fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl | hi
    · simp [h,ne]
    · exact eq i hi
  | true =>
    refine ⟨_,add_small hz hw,fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl | hi
    · simp [h,one,ne]
    · simp [eq i hi,zero i hi]

private theorem realize_free {D : Finset (Group N)} (free : Free (N:=N) D)
    (y : Group N → Bool) (S : Finset (Group N)) (sub : S ⊆ D) :
    ∃ z : Group N → Bool, (reader N z).val < 2 ∧ ∀ j ∈ S, z j = y j := by
  induction S using Finset.induction_on with
  | empty =>
    let z : Group N → Bool := fun _ => false
    have e : (reader N z).val = 0 := by simpa [z] using reader_add N z z
    exact ⟨z,by omega,by simp⟩
  | @insert i S hi ih =>
    have sub' : S ⊆ D := (insert_subset_iff.mp sub).2
    obtain ⟨z,hz,eq⟩ := ih sub'
    by_cases h : z i = y i
    · exact ⟨z,hz,by simpa using And.intro h eq⟩
    obtain ⟨w,hw,flip⟩ := free i ((insert_subset_iff.mp sub).1)
    refine ⟨_,add_small hz hw,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · simp only [flip _ ((insert_subset_iff.mp sub).1), decide_true]
      exact (by decide : ∀ a b : Bool, a ≠ b → (a ^^ true) = b) _ _ h
    · have ne : j ≠ i := fun e => hi (e ▸ hj)
      simp [eq j hj,flip j (sub' hj),ne]

/-- Extend independent projected coordinates until they specify a unique
    pattern of syndrome zero or one. The other groups can show both halves. -/
theorem information_set (S : Finset (Group N))
    (free : ∀ j ∈ S, ∃ z : Group N → Bool, (reader N z).val < 2 ∧ ∀ i ∈ S, z i = decide (i = j)) :
    ∃ D : Finset (Group N), S ⊆ D ∧
      (∀ y : Group N → Bool, ∃ z : Group N → Bool, (reader N z).val < 2 ∧ ∀ j ∈ D, z j = y j) ∧
      ∀ x y : Group N → Bool, (reader N x).val < 2 → (reader N y).val < 2 →
        (∀ j ∈ D, x j = y j) → x = y := by
  let P := univ.filter fun D : Finset (Group N) => S ⊆ D ∧ Free (N:=N) D
  obtain ⟨D,hd,maxD⟩ := exists_max_image P card ⟨S,mem_filter.mpr ⟨mem_univ _,Subset.rfl,free⟩⟩
  obtain ⟨sub,fd⟩ := (mem_filter.mp hd).2
  refine ⟨D,sub,fun y => realize_free fd y D Subset.rfl,?_⟩
  intro x y hx hy eq
  funext j
  by_contra ne
  have out : j ∉ D := fun h => ne (eq j h)
  have next := extend_free fd j _ (add_small hx hy) (fun i hi => by simp [eq i hi])
    ((by decide : ∀ a b : Bool, a ≠ b → (a ^^ b) = true) _ _ ne)
  have le := maxD (insert j D) (mem_filter.mpr ⟨mem_univ _,sub.trans (subset_insert _ _),next⟩)
  rw [card_insert_of_notMem out] at le
  omega

#check information_set
#print axioms information_set
end
end PartialComposition.Secret.Linear.ParityPrice
