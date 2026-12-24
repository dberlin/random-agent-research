module

public import JointAddress
public import JointSelect
public import JointGrid

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F X Y J : Type} [Field F] {s t q : ℕ}

def cross (q s t : ℕ) : Finset (Fin q × Fin q) :=
  Finset.univ.filter fun p => p.1.val < s ∨ p.2.val < t

/-- Test the initial coordinates, padding a short axis with zero readings. -/
def initial (q s : ℕ) (i : Fin s) : Dual F (Fin q → F) :=
  if h : i.val < q then LinearMap.proj ⟨i.val,h⟩ else 0

theorem cross_zero (N : Fin q → Fin q → F)
    (hr : ∀ i, rowOutput (initial q s i) N = 0)
    (hc : ∀ j, colOutput (initial q t j) N = 0) : sample (cross q s t) N = 0 := by
  funext z
  obtain ⟨⟨x,y⟩,hz⟩ := z
  change N x y = 0
  rcases (Finset.mem_filter.mp hz).2 with h | h
  · have e := hr ⟨x.val,h⟩
    simp only [initial, dite_eq_left x.isLt] at e
    exact congrFun e y
  · have e := hc ⟨y.val,h⟩
    simp only [initial, dite_eq_left y.isLt] at e
    exact congrFun e x

variable [Fintype X] [Fintype Y]

/-- For one space the construction needs no field-size assumption. -/
theorem cross_witness (W : Submodule F (X → Y → F))
    (r : Fin s → Dual F (X → F)) (c : Fin t → Dual F (Y → F))
    (det : Detects W r c) (dim : finrank F W ≤ q) :
    ∃ (P : (X → F) →ₗ[F] (Fin q → F)) (Q : (Y → F) →ₗ[F] (Fin q → F)),
      ∀ M ∈ W, sample (cross q s t) (compressPair P Q M) = 0 → M = 0 := by
  obtain ⟨K, inst, a, b, size, shape, sep⟩ := select_readings W r c det dim
  obtain ⟨P,u,hu,hR⟩ := prefix_address a r size
  obtain ⟨Q,v,hv,hC⟩ := prefix_address b c size
  refine ⟨P,Q,fun M hm h => sep M hm fun i => ?_⟩
  have hit : (u i,v i) ∈ cross q s t :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (shape i).imp (hR i) (hC i)⟩
  have e := congrFun h ⟨(u i,v i),hit⟩
  change ((LinearMap.proj (v i)).comp Q) (rowOutput ((LinearMap.proj (u i)).comp P) M) = 0 at e
  rwa [hu,hv] at e

theorem faithful {V Z : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup Z] [Module F Z] (W : Submodule F V) (L : V →ₗ[F] Z) :
    (∀ v ∈ W, L v = 0 → v = 0) ↔ finrank F W ≤ finrank F (W.map L) := by
  have h := (L.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h
  constructor
  · intro sep
    have zero : LinearMap.ker (L.domRestrict W) = ⊥ := by
      exact eq_bot_iff.mpr fun v hv => Subtype.ext (sep v v.property (LinearMap.mem_ker.mp hv))
    rw [zero, finrank_bot] at h
    omega
  · intro le v hv eq
    have zero : LinearMap.ker (L.domRestrict W) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have mem : (⟨v,hv⟩ : W) ∈ LinearMap.ker (L.domRestrict W) := LinearMap.mem_ker.mpr eq
    rw [zero, Submodule.mem_bot] at mem
    exact congrArg Subtype.val mem

/-- No separate nonloss hypothesis. A common rectangle of width the largest
space dimension suffices, even for different budgets and a prescribed infinite
subfield. Neither the witnessing tests nor their output spaces need be shared. -/
theorem common_rectangle [Finite J] (B : Subfield F) [Infinite B]
    (W : J → Submodule F (X → Y → F)) (s t : J → ℕ)
    (dim : ∀ j, finrank F (W j) ≤ q)
    (tests : ∀ j, ∃ (r : Fin (s j) → Dual F (X → F)) (c : Fin (t j) → Dual F (Y → F)),
      Detects (W j) r c) :
    ∃ (P : (X → F) →ₗ[F] (Fin q → F)) (Q : (Y → F) →ₗ[F] (Fin q → F)),
      (∀ u : X → F, (∀ x, u x ∈ B) → ∀ i, P u i ∈ B) ∧
      (∀ v : Y → F, (∀ y, v y ∈ B) → ∀ i, Q v i ∈ B) ∧
      ∀ j, Set.InjOn (compressPair P Q) (W j) ∧
        Detects ((W j).map (compressPair P Q)) (initial q (s j)) (initial q (t j)) := by
  choose r c det using tests
  choose A D sep using fun j => cross_witness (W j) (r j) (c j) (det j) (dim j)
  let S j := cross q (s j) (t j)
  obtain ⟨P,Q,hP,hQ,maximal⟩ := common_sample_rank B W S
  refine ⟨P,Q,hP,hQ,fun j => ?_⟩
  have good := (faithful (W j) ((sample (S j)).comp (compressPair P Q))).mpr
    (((faithful (W j) ((sample (S j)).comp (compressPair (A j) (D j)))).mp (sep j)).trans
      (maximal j (A j) (D j)))
  constructor
  · intro M hm N hn h
    apply sub_eq_zero.mp
    exact good _ ((W j).sub_mem hm hn) (by rw [LinearMap.comp_apply, map_sub, h, sub_self, map_zero])
  · rintro _ ⟨M,hm,rfl⟩ hr hc
    rw [good M hm (cross_zero _ hr hc), map_zero]

#check cross_witness
#print axioms cross_witness
#check common_rectangle
#print axioms common_rectangle
end SliceCore.Block.JointKernel
