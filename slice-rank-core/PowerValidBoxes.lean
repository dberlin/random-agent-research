module

public import PowerIterationGraph

/-! Theorem 32: the tuple condition in the paper and the edge masks used
by the iteration give the same attainable energies and slice ranks. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset PivotSchedule

variable {I L F : Type} {X : I → Type} (G : SimpleGraph I) (label : ∀ i, X i → L)

/-- Only adjacent axes must have disjoint label images. -/
def EdgeDisjointSides (S : ∀ i, Finset (X i)) : Prop :=
  ∀ i j, G.Adj i j → Disjoint ((S i).image (label i)) ((S j).image (label j))

/-- A conflict on an edge extends to a tuple precisely when the other
coordinates can be filled. No injectivity of the label maps is needed. -/
theorem validBox_iff (S : ∀ i, Finset (X i)) :
    ValidBox G.Adj label S ↔ IsEmpty (∀ i, S i) ∨ EdgeDisjointSides G label S := by
  constructor
  · intro ok
    rcases isEmpty_or_nonempty (∀ i, S i) with empty | inhabited
    · exact Or.inl empty
    obtain ⟨x⟩ := inhabited
    right
    intro i j edge
    apply disjoint_left.mpr
    intro l hi hj
    obtain ⟨a,ha,ea⟩ := mem_image.mp hi
    obtain ⟨b,hb,eb⟩ := mem_image.mp hj
    let y := Function.update (Function.update x i ⟨a,ha⟩) j ⟨b,hb⟩
    have diff : label i a ≠ label j b := by
      simpa only [y,Function.update_of_ne edge.ne,Function.update_self] using ok y i j edge
    exact diff (ea.trans eb.symm)
  · rintro (empty | sep) x
    · exact (empty.false x).elim
    intro i j edge e
    exact disjoint_left.mp (sep i j edge) (mem_image.mpr ⟨_,(x i).property,e⟩)
      (mem_image.mpr ⟨_,(x j).property,rfl⟩)

variable [Fintype I]

/-- The availability mask used in `testMaximum` tests exactly the edges,
even on boxes with an empty side. -/
theorem admissible_iff_edgeDisjoint (S : ∀ i, Finset (X i)) :
    Admissible G.Adj label S ↔ EdgeDisjointSides G label S := by
  constructor
  · intro ok i j edge
    apply disjoint_left.mpr
    intro l hi hj
    obtain ⟨a,ha,ea⟩ := mem_image.mp hi
    obtain ⟨b,hb,eb⟩ := mem_image.mp hj
    exact ok i a ha j (mem_univ _) edge b hb (ea.trans eb.symm)
  · intro sep i a ha j _ edge b hb eq
    exact disjoint_left.mp (sep i j edge) (mem_image.mpr ⟨a,ha,eq⟩)
      (mem_image_of_mem _ hb)

theorem validBox_iff_empty_or_admissible (S : ∀ i, Finset (X i)) :
    ValidBox G.Adj label S ↔ IsEmpty (∀ i, S i) ∨ Admissible G.Adj label S := by
  rw [validBox_iff, admissible_iff_edgeDisjoint]

/-- Replace an empty valid test by the all-empty mask. This preserves
any score constant on empty products, including when no valid tuple exists. -/
theorem validBox_scores {α : Type} (score : (∀ i, Finset (X i)) → α) (z : α)
    (hz : ∀ S : ∀ i, Finset (X i), IsEmpty (∀ i, S i) → score S = z) :
    {v | ∃ S, ValidBox G.Adj label S ∧ score S = v} =
      {v | ∃ S, Admissible G.Adj label S ∧ score S = v} := by
  ext v
  constructor
  · rintro ⟨S,ok,rfl⟩
    rcases (validBox_iff_empty_or_admissible G label S).mp ok with empty | adm
    · let Z : ∀ i, Finset (X i) := fun _ => ∅
      have no : IsEmpty (∀ i, Z i) :=
        ⟨fun x => empty.false (fun i => (notMem_empty _ (x i).property).elim)⟩
      exact ⟨Z,fun _ _ h => (notMem_empty _ h).elim,(hz Z no).trans (hz S empty).symm⟩
    · exact ⟨S,adm,rfl⟩
  · rintro ⟨S,adm,rfl⟩
    exact ⟨S,(validBox_iff_empty_or_admissible G label S).mpr (.inr adm),rfl⟩

variable [Field F] (T : (∀ i, X i) → F) {s : ℝ}

theorem boxEnergy_empty (hs : 1 < s) (S : ∀ i, Finset (X i)) (empty : IsEmpty (∀ i, S i)) :
    boxEnergy s T S = 0 := by
  rcases isEmpty_or_nonempty I with none | someAxis
  · exact (empty.false fun i => (none.false i).elim).elim
  have zero : box T S = 0 := funext fun _ => funext fun x => (empty.false x).elim
  rw [boxEnergy,zero,energy_zero hs (fun _ => zero_lt_one)]

variable [∀ i, Fintype (X i)]

/-- The actual greatest energy on tuple-valid boxes is the iteration's
`testMaximum`, with a witness, also when the greatest energy is zero. -/
theorem testMaximum_valid (hs : 1 < s) : IsGreatest
    {v | ∃ S, ValidBox G.Adj label S ∧ boxEnergy s T S = v} (testMaximum s G.Adj label T) := by
  rw [validBox_scores G label (boxEnergy s T) 0 (boxEnergy_empty T hs)]
  refine ⟨⟨_,(maximizing_test s G.Adj label T).choose_spec.1,rfl⟩,?_⟩
  rintro _ ⟨S,adm,rfl⟩
  exact box_le_maximum s T adm

theorem testMaximum_eq_valid_sup (hs : 1 < s) :
    testMaximum s G.Adj label T = sSup {v | ∃ S, ValidBox G.Adj label S ∧ boxEnergy s T S = v} :=
  (testMaximum_valid G label T hs).csSup_eq.symm

/-- Conversely the tuple-based rank maximum is realized with disjoint
label images on every edge, even if its original witness was empty. -/
theorem testRank_edgeDisjoint [Nonempty I] : IsGreatest
    {n | ∃ S, EdgeDisjointSides G label S ∧ Rect.rank (box T S ()) = n}
    (testRank G.Adj label T) := by
  have zero (S : ∀ i, Finset (X i)) (empty : IsEmpty (∀ i, S i)) :
      Rect.rank (box T S ()) = 0 := by
    have eq : box T S () = 0 := funext fun x => (empty.false x).elim
    rw [eq,zero_rank]
  have best := testRank_greatest G.Adj label T
  rw [validBox_scores G label (fun S => Rect.rank (box T S ())) 0 zero] at best
  simpa only [admissible_iff_edgeDisjoint] using best

#check validBox_iff
#check validBox_iff_empty_or_admissible
#check testMaximum_valid
#check testMaximum_eq_valid_sup
#check testRank_edgeDisjoint
#print axioms validBox_iff
#print axioms admissible_iff_edgeDisjoint
#print axioms validBox_iff_empty_or_admissible
#print axioms validBox_scores
#print axioms boxEnergy_empty
#print axioms testMaximum_valid
#print axioms testMaximum_eq_valid_sup
#print axioms testRank_edgeDisjoint
end SliceCore.TensorTransport.Power
