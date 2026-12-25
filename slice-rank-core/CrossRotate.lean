module

public import CrossBasis

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Cross
open Module Block Block.TensorBasis
variable {K : Type} [Field K] {m n p a b c q : ℕ}

/-- Read a coordinate of the rotated tensor in the original grid. -/
def rotateIndex : Grid n p m ≃ Grid m n p :=
  ⟨fun t => (t.2.2,t.1,t.2.1), fun t => (t.2.1,t.2.2,t.1), fun _ => rfl, fun _ => rfl⟩

theorem rotate_apply (T : Grid m n p → K) (t : Grid n p m) :
    rotate T t = T (t.2.2,t.1,t.2.1) := rfl

private theorem interchange (A : (Fin m → K) →ₗ[K] (Fin a → K))
    (B : (Fin n → K) →ₗ[K] (Fin b → K)) (T : Fin m → Fin n → K) (x : Fin a) (y : Fin b) :
    A (fun i => B (T i) y) x = B (fun j => A (fun i => T i j) x) y := by
  let e (i : Fin m) := fun j => if i = j then (1 : K) else 0
  have expand (u : Fin m → K) : A u x = ∑ i, A (e i) x * u i := by
    change ((LinearMap.proj x).comp A) u = _
    rw [LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h : (fun j => A (fun i => T i j) x) = ∑ i, A (e i) x • T i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact expand _
  rw [h, map_sum, expand]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]

/-- Rotation commutes with independent maps, including quotient maps. -/
theorem rotate_triple (A : (Fin m → K) →ₗ[K] (Fin a → K))
    (B : (Fin n → K) →ₗ[K] (Fin b → K)) (C : (Fin p → K) →ₗ[K] (Fin c → K))
    (T : Grid m n p → K) :
    rotate (tripleMap A B C T) = tripleMap B C A (rotate T) := by
  funext t
  change A (fun i => B (fun j => C (fun k => T (i,j,k)) t.2.1) t.1) t.2.2 = _
  rw [interchange A B (fun i j => C (fun k => T (i,j,k)) t.2.1)]
  exact congrFun (congrArg B (funext fun j =>
    interchange A C (fun i k => T (i,j,k)) t.2.2 t.2.1)) t.1

theorem rotate_triple_comp (A : (Fin m → K) →ₗ[K] (Fin a → K))
    (B : (Fin n → K) →ₗ[K] (Fin b → K)) (C : (Fin p → K) →ₗ[K] (Fin c → K)) :
    rotate.comp (tripleMap A B C) = (tripleMap B C A).comp rotate :=
  LinearMap.ext (rotate_triple A B C)

variable {S U : Submodule K (Grid m n p → K)}

theorem Best.rotate (best : Best U) : Best (U.map Cross.rotate) := by
  intro D _ f A B C
  rw [← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_assoc,
    ← rotate_triple_comp, ← LinearMap.comp_assoc]
  exact best D (fun i => rotateIndex (f i)) C A B

/-- Cycle singleton spaces and cylinder generators without changing the budget. -/
def turn (H : Presentation S U q) : Presentation (S.map rotate) (U.map rotate) q where
  X := H.Y
  Y := H.Z
  Z := H.X
  d := H.h₂
  h₁ := H.d
  h₂ := H.h₁
  g := H.g
  P := H.R
  Q := fun l j i => H.P l i j
  R := fun l k i => H.Q l i k
  G := fun l => rotate (H.G l)
  budget := by
    have := H.budget
    omega
  left T h := ⟨T ∘ rotateIndex.symm, H.middle _ (fun i k => h k i), rfl⟩
  middle T h := ⟨T ∘ rotateIndex.symm, H.last _ (fun i j => h j i), rfl⟩
  last T h := ⟨T ∘ rotateIndex.symm, H.left _ (fun j k => h j k), rfl⟩
  xy l u := ⟨_, H.yz l u, rfl⟩
  xz l v := ⟨_, H.xy l v, rfl⟩
  yz l w := ⟨_, H.xz l w, rfl⟩
  cover := by
    rintro _ ⟨T,hT,rfl⟩
    obtain ⟨A,B,C,u,v,w,r,hx,hy,hz,rfl⟩ := H.cover T hT
    refine ⟨rotate B,rotate C,rotate A,w,u,v,r,fun k i => hy i k,fun j i => hz i j,hx,?_⟩
    funext t
    simp only [rotate_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    ac_rfl

variable {I : Type} [Fintype I] [LinearOrder I]

theorem leads_rotate (e : Grid m n p ≃ I) (U : Submodule K (Grid m n p → K)) :
    Leads (rotateIndex.trans e) (U.map rotate) = rotateIndex ⁻¹' Leads e U := by
  ext t
  simp only [Leads, Set.mem_ofPred_eq, Set.mem_preimage, mem_probePivots]
  constructor
  · rintro ⟨⟨_,u,hu,rfl⟩,ne,earlier⟩
    exact ⟨⟨u,hu⟩,ne,earlier⟩
  · rintro ⟨u,ne,earlier⟩
    exact ⟨⟨rotate u,u.val,u.property,rfl⟩,ne,earlier⟩

theorem isLowerSet_leads_rotate {e : Grid m n p ≃ I} (down : IsLowerSet (Leads e U)) :
    IsLowerSet (Leads (rotateIndex.trans e) (U.map rotate)) := by
  rw [leads_rotate]
  intro s t h ht
  exact down (a := rotateIndex s) (b := rotateIndex t) ⟨h.2.2,h.1,h.2.1⟩ ht

#check rotate_triple
#print axioms rotate_triple
#check rotate_triple_comp
#print axioms rotate_triple_comp
#check Best.rotate
#print axioms Best.rotate
#check turn
#print axioms turn
#check leads_rotate
#print axioms leads_rotate
#check isLowerSet_leads_rotate
#print axioms isLowerSet_leads_rotate
end SliceCore.Corner.Cross
