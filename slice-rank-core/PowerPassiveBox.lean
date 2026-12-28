module

public import PowerPassiveBoxGreedy
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! The passive-edge part of Theorem 33. Vertices are axis-label pairs;
only pairs actually used by the finite alphabets enter the sampler.
Equal labels on nonadjacent axes give compatible requirements. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive
open Classical Finset PivotSchedule

variable {J L : Type} [Fintype J] {Y : J → Type}
  (G : SimpleGraph J) (label : ∀ i, Y i → L)

/-- Sides must be disjoint along edges, even for an empty product box. -/
abbrev Box := {B : ∀ i, Finset (Y i) // Admissible G.Adj label B}

def Contains (B : Box G label) (p : ∀ i, Y i) : Prop := ∀ i, p i ∈ B.val i

variable [∀ i, Fintype (Y i)]

/-- Actual weights on the finite set of admissible boxes, aggregated
when more than one outcome produces the same box. -/
def Fractional (w : Box G label → ℝ) : Prop :=
  0 ≤ w ∧ ∀ p, Valid G.Adj label p →
    1 ≤ ∑ B ∈ univ.filter (fun B => Contains G label B p), w B

private def conflicts (v : J × L) : Finset (J × L) :=
  (G.neighborFinset v.1).image (fun i => (i,v.2))

private theorem conflict_iff (v u : J × L) :
    u ∈ conflicts G v ↔ G.Adj v.1 u.1 ∧ v.2 = u.2 := by
  rcases u with ⟨j,l⟩
  simp [conflicts]

private theorem conflict_card (v : J × L) : #(conflicts G v) = G.degree v.1 := by
  unfold conflicts
  rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    G.card_neighborFinset_eq_degree]

private def sides (D : Finset (J × L)) (i : J) : Finset (Y i) :=
  univ.filter fun x => (i,label i x) ∈ D

private theorem sides_ok (D : Finset (J × L)) (h : Independent (conflicts G) D) :
    Admissible G.Adj label (sides label D) := by
  intro i x hx j _ edge y hy eq
  exact h _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 ((conflict_iff G _ _).mpr ⟨edge,eq⟩)

/-- A cover of exactly the product mass. No assumption of injectivity,
nonempty passive axes or alphabets, or a finite ambient label type. -/
theorem exists_fractional :
    ∃ w, Fractional G label w ∧ (∑ B, w B) = ∏ i, ((G.degree i : ℝ)+1) := by
  let N := conflicts (L:=L) G
  let A := univ.biUnion fun i => univ.image fun x : Y i => (i,label i x)
  have symm (v u : J × L) (h : u ∈ N v) : v ∈ N u := by
    obtain ⟨e,l⟩ := (conflict_iff G _ _).mp h
    exact (conflict_iff G _ _).mpr ⟨e.symm,l.symm⟩
  have irr (v : J × L) : v ∉ N v := fun h => ((conflict_iff G _ _).mp h).1.ne rfl
  obtain ⟨Ω,U,q,D,pos,norm,good,cover⟩ := greedy N symm irr A
  let b (z : U) : Box G label := ⟨sides label (D z.val),
    sides_ok G label _ (good _ z.property).2⟩
  let M := ∏ i, ((G.degree i : ℝ)+1)
  let w (B : Box G label) := M * ∑ z ∈ U.attach, if b z = B then q z.val else 0
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · intro B
    exact mul_nonneg (prod_nonneg fun _ _ => by positivity)
      (sum_nonneg fun z _ => ite_nonneg (pos _ z.property) le_rfl)
  · intro p hp
    let f := fun i => (i,label i (p i))
    let S := univ.image f
    have sub : S ⊆ A := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (mem_univ (p i))⟩
    have ind : Independent N S := by
      intro v hv u hu h
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hu
      obtain ⟨e,l⟩ := (conflict_iff G _ _).mp h
      exact hp i j e l
    have bound := cover S sub ind
    have cost : (∏ v ∈ S, ((#(N v) : ℝ)+1)) = M := by
      unfold S
      rw [prod_image (fun _ _ _ _ h => congrArg Prod.fst h)]
      exact prod_congr rfl fun i _ => by rw [show #(N (f i)) = G.degree i from conflict_card G _]
    rw [cost, ← sum_attach U] at bound
    unfold w
    rw [← mul_sum, sum_comm]
    refine bound.trans_eq (congrArg (M * ·) (sum_congr rfl fun z _ => ?_))
    rw [sum_ite_eq]
    have iff : S ⊆ D z.val ↔ Contains G label (b z) p := by
      constructor
      · exact fun h i => mem_filter.mpr ⟨mem_univ _,h (mem_image_of_mem f (mem_univ i))⟩
      · intro h v hv
        obtain ⟨i,_,rfl⟩ := mem_image.mp hv
        exact (mem_filter.mp (h i)).2
    simp only [mem_filter, mem_univ, true_and, iff]
  · unfold w
    rw [← mul_sum, sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    rw [sum_attach U q, norm, mul_one]

#check exists_fractional
#print axioms exists_fractional
end SliceCore.TensorTransport.Power.Passive
