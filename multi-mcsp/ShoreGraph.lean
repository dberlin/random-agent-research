module

public import OrderReversal

@[expose] public section
noncomputable section
namespace Multi.OrderReversal
open Finset Classical

abbrev ShoreVertex (h : ℕ) := Bool × Fin 3 × Fin h

variable {h : ℕ}

theorem shore_vertices (h : ℕ) : Fintype.card (ShoreVertex h) = 6*h := by
  simp [ShoreVertex, ← Nat.mul_assoc]

def shoreLabel : (Fin 3 × Fin 3) ≃ Fin 9 :=
  Fintype.equivOfCardEq (by simp)

def shoreEdge (g : Graphs h) (p : (Fin 3 × Fin 3) × Fin h) :
    Finset (ShoreVertex h) :=
  {(false,p.1.1,p.2), (true,p.1.2,g (shoreLabel p.1) p.2)}

def shore (g : Graphs h) : Finset (Finset (ShoreVertex h)) := univ.image (shoreEdge g)

private theorem compareEdge {g f : Graphs h} {p q : (Fin 3 × Fin 3) × Fin h}
    (he : shoreEdge g p = shoreEdge f q) :
    p = q ∧ g (shoreLabel p.1) p.2 = f (shoreLabel q.1) q.2 := by
  have l : (false,p.1.1,p.2) ∈ shoreEdge f q := he ▸ (by simp [shoreEdge] :
    (false,p.1.1,p.2) ∈ shoreEdge g p)
  have r : (true,p.1.2,g (shoreLabel p.1) p.2) ∈ shoreEdge f q := by rw [← he]; simp [shoreEdge]
  simp [shoreEdge] at l r
  exact ⟨Prod.ext (Prod.ext l.1 r.1) l.2, r.2⟩

theorem shore_injective : Function.Injective (shore (h := h)) := by
  intro g f he
  funext n
  obtain ⟨p,rfl⟩ := shoreLabel.surjective n
  apply Equiv.ext
  intro x
  have hm : shoreEdge g (p,x) ∈ shore f := by rw [← he]; exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨q,_,hq⟩ := mem_image.mp hm
  obtain ⟨rfl,hx⟩ := compareEdge hq
  exact hx.symm

variable (g : Graphs h)

theorem shore_graph : Graph (shore g) := by
  intro e he
  obtain ⟨p,_,rfl⟩ := mem_image.mp he
  exact card_pair (by simp)

theorem shore_card : (shore g).card = 9*h := by
  unfold shore
  rw [card_image_of_injective _ (fun _ _ he => (compareEdge he).1)]
  simp

theorem shore_degree (v : ShoreVertex h) : #{e ∈ shore g | v ∈ e} = 3 := by
  rcases v with ⟨b,i,x⟩
  cases b
  · let f := fun j : Fin 3 => shoreEdge g ((i,j),x)
    have eq : {e ∈ shore g | (false,i,x) ∈ e} = univ.image f := by
      ext e
      constructor
      · intro he
        obtain ⟨hm,hv⟩ := mem_filter.mp he
        obtain ⟨⟨⟨a,j⟩,y⟩,_,rfl⟩ := mem_image.mp hm
        simp [shoreEdge] at hv
        obtain ⟨rfl,rfl⟩ := hv
        exact mem_image_of_mem f (mem_univ j)
      · intro he
        obtain ⟨j,_,rfl⟩ := mem_image.mp he
        exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), by simp [f, shoreEdge]⟩
    have inj : Function.Injective f := fun _ _ he =>
      congrArg (fun p => p.1.2) (compareEdge he).1
    rw [eq, card_image_of_injective _ inj]
    simp
  · let f := fun j : Fin 3 => shoreEdge g ((j,i),(g (shoreLabel (j,i))).symm x)
    have eq : {e ∈ shore g | (true,i,x) ∈ e} = univ.image f := by
      ext e
      constructor
      · intro he
        obtain ⟨hm,hv⟩ := mem_filter.mp he
        obtain ⟨⟨⟨j,a⟩,y⟩,_,rfl⟩ := mem_image.mp hm
        simp [shoreEdge] at hv
        obtain ⟨rfl,rfl⟩ := hv
        exact mem_image.mpr ⟨j,mem_univ _,by simp [f]⟩
      · intro he
        obtain ⟨j,_,rfl⟩ := mem_image.mp he
        exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), by simp [f, shoreEdge]⟩
    have inj : Function.Injective f := fun _ _ he =>
      congrArg (fun p => p.1.1) (compareEdge he).1
    rw [eq, card_image_of_injective _ inj]
    simp

/-- Project both ends of each diagonal matching onto its left-hand index. -/
theorem shore_cover (k : ℕ) :
    (∃ C, Cover (shore g) C ∧ C.card ≤ k) ↔ 3*h ≤ k := by
  constructor
  · rintro ⟨C,hC,hk⟩
    let proj := fun v : ShoreVertex h =>
      (v.2.1, if v.1 then (g (shoreLabel (v.2.1,v.2.1))).symm v.2.2 else v.2.2)
    have sub : univ ⊆ C.image proj := by
      rintro ⟨i,x⟩ _
      obtain ⟨v,hv,hm⟩ := hC (shoreEdge g ((i,i),x)) (mem_image_of_mem _ (mem_univ _))
      refine mem_image.mpr ⟨v,hm,?_⟩
      simp only [shoreEdge,mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [proj]
    simpa using (card_le_card sub).trans (card_image_le.trans hk)
  · intro hk
    refine ⟨univ.image (fun p : Fin 3 × Fin h => (false,p)), ?_, card_image_le.trans ?_⟩
    · intro e he
      obtain ⟨p,_,rfl⟩ := mem_image.mp he
      exact ⟨(false,p.1.1,p.2),by simp [shoreEdge],mem_image_of_mem _ (mem_univ _)⟩
    · simpa using hk

/-- A right vertex reaches any left class in one step, a left vertex in two. -/
theorem shore_reach (i : Fin 3) (v : ShoreVertex h) :
    ∃ x : Fin h, Relation.ReflTransGen (fun a b => ({a,b} : Finset _) ∈ shore g)
      v (false,i,x) := by
  have step (j : Fin 3) (y : Fin h) :
      ({(true,j,y),(false,i,(g (shoreLabel (i,j))).symm y)} : Finset _) ∈ shore g := by
    exact mem_image.mpr ⟨((i,j),(g (shoreLabel (i,j))).symm y),mem_univ _,
      by simp [shoreEdge, pair_comm]⟩
  rcases v with ⟨b,j,y⟩
  cases b
  · refine ⟨_, Relation.ReflTransGen.tail (Relation.ReflTransGen.single ?_)
      (step 0 (g (shoreLabel (j,0)) y))⟩
    exact mem_image.mpr ⟨((j,0),y),mem_univ _,rfl⟩
  · exact ⟨_, Relation.ReflTransGen.single (step j y)⟩

#check shore_vertices
#check shore_injective
#check shore_graph
#check shore_card
#check shore_degree
#check shore_cover
#check shore_reach
#print axioms shore_vertices
#print axioms shore_injective
#print axioms shore_graph
#print axioms shore_card
#print axioms shore_degree
#print axioms shore_cover
#print axioms shore_reach
end Multi.OrderReversal
