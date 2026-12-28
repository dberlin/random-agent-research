module

public import PowerTrialCore
public import PowerTrialChoice
public import PowerColourStep

/-! Reference sides retain the current availability and respect the
neighbours of the chosen active core and of every member of its list.
Only active labels are forbidden to the members assigned to the trial. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive
open Classical Finset PivotSchedule

variable {I J K L : Type} [Fintype I] [Fintype J]
  {X : I → Type} {Y : J → Type}
  (H : SimpleGraph I) (C : I → J → Prop)
  (a : ∀ i, X i → L) (b : ∀ j, Y j → L)

def reference (D S : ∀ i, Finset (X i)) (Q : Finset (∀ j, Y j)) (i : I) :=
  (D i).filter fun x => Available H.Adj a univ S i x ∧
    ∀ p ∈ Q, ∀ j, C i j → a i x ≠ b j (p j)

variable {H C a b} {G : SimpleGraph J} {D S P U : ∀ i, Finset (X i)}
  {Q R : Finset (∀ j, Y j)}

theorem Test.in_reference (ok : Test H G C a b D S Q) (i : I) :
    S i ⊆ reference H C a b D S Q i := by
  intro x hx
  exact mem_filter.mpr ⟨ok.inside i hx,ok.good i x hx,
    fun p hp j edge => ok.compatible p hp i j edge x hx⟩

theorem Test.reference_patch [∀ i, Fintype (X i)] (ok : Test H G C a b D S Q)
    (c : I → K) (proper : ∀ i j, H.Adj i j → c i ≠ c j) (k : K) :
    Test H G C a b D (patch c S (reference H C a b D S Q) k) Q := by
  have sub := patch_sub c ok.in_reference k
  have inc (i : I) : reference H C a b D S Q i ⊆ side H.Adj a S i := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩
  refine ⟨fun i _ hx => (mem_filter.mp (sub i hx)).1,?_,ok.eligible,?_⟩
  · exact admissible_subset (patch_admissible (fun h => h.symm) ok.good c proper k)
      (patch_mono c S inc k)
  · exact fun p hp i j edge _ hx => (mem_filter.mp (sub i hx)).2.2 p hp j edge

omit [Fintype J] in
private theorem active_mem {i : I} (x : X i) (hx : x ∈ S i) : a i x ∈ activeLabels a S :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hx⟩

/-- Every later test using the assigned class can be enlarged in the
original trial. The enlarged list need not be pairwise compatible. -/
theorem Test.enlarge (ok : Test H G C a b D S Q)
    (piv : Admissible H.Adj a P) (pin : ∀ i, P i ⊆ reference H C a b D S Q i)
    (later : Test H G C a b D U R)
    (removed : ∀ i, ∀ x ∈ U i, a i x ∉ (footprint a b S P Q).all)
    (assigned : ∀ p ∈ R, Disjoint (footprint a b S P Q).active (tupleLabels b p)) :
    let Z := fun i => S i ∪ P i ∪ U i
    (∀ i, Z i ⊆ reference H C a b D S Q i) ∧ Test H G C a b D Z (Q ∪ R) := by
  let B := fun i => S i ∪ P i
  have old (i : I) : B i ⊆ reference H C a b D S Q i := union_subset (ok.in_reference i) (pin i)
  have mem (i : I) (x : X i) (hx : x ∈ B i) : a i x ∈ (footprint a b S P Q).active := by
    rcases mem_union.mp hx with h | h
    · exact mem_union_left _ (active_mem x h)
    · exact mem_union_right _ (active_mem x h)
  have cross (i : I) (x : X i) (hx : x ∈ U i) : Available H.Adj a univ B i x := by
    intro j _ _ y hy e
    exact removed i x hx (mem_union_left _ (e.symm ▸ mem j y hy))
  have inc (i : I) : B i ∪ U i ⊆ reference H C a b D S Q i := by
    refine union_subset (old i) ?_
    intro x hx
    refine mem_filter.mpr ⟨later.inside i hx,?_,?_⟩
    · exact fun j hj edge y hy => cross i x hx j hj edge y (mem_union_left _ hy)
    · intro p hp j _ e
      exact removed i x hx (mem_union_right _ (mem_biUnion.mpr
        ⟨p,hp,mem_image.mpr ⟨j,mem_univ _,e.symm⟩⟩))
  have adm : Admissible H.Adj a B := Admissible.join (fun h => h.symm) ok.good piv
    (fun i _ hx => (mem_filter.mp (pin i hx)).2.1)
  refine ⟨inc,fun i _ hx => (mem_filter.mp (inc i hx)).1,
    Admissible.join (fun h => h.symm) adm later.good cross,?_,?_⟩
  · intro p hp
    exact (mem_union.mp hp).elim (ok.eligible p) (later.eligible p)
  · intro p hp i j edge x hx
    rcases mem_union.mp hp with hq | hr
    · exact (mem_filter.mp (inc i hx)).2.2 p hq j edge
    rcases mem_union.mp hx with hb | hu
    · intro e
      exact disjoint_left.mp (assigned p hr) (mem i x hb) (mem_image.mpr ⟨j,mem_univ _,e.symm⟩)
    · exact later.compatible p hr i j edge x hu

#print axioms Test.in_reference
#print axioms Test.reference_patch
#print axioms Test.enlarge
end SliceCore.TensorTransport.Power.Passive
