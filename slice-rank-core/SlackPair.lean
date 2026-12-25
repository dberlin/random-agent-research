module

public import JointProfile
public import JointSupplied

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F X Y U V D E J : Type} [Field F] {s t q : ℕ}

/-- Append arbitrary readings without changing the first block. -/
def stack (P : (X → F) →ₗ[F] (U → F)) (A : (X → F) →ₗ[F] (D → F)) :
    (X → F) →ₗ[F] (U ⊕ D → F) :=
  LinearMap.pi (Sum.elim (fun i => (LinearMap.proj i).comp P)
    (fun i => (LinearMap.proj i).comp A))

def firstBlock : (U ⊕ D → F) →ₗ[F] (U → F) :=
  LinearMap.pi fun i => LinearMap.proj (.inl i)

/-- Budgets past the end of the first block are padded by zero tests. -/
def initialBlock (D : Type) (q s : ℕ) (i : Fin s) : Dual F (Fin q ⊕ D → F) :=
  (initial q s i).comp firstBlock

private theorem transfer [Fintype U] [Fintype D]
    (W : Submodule F (X → Y → F)) (C : (X → Y → F) →ₗ[F] (U → V → F))
    (L : (U → F) →ₗ[F] (D → F)) (R : (V → F) →ₗ[F] (E → F))
    (r : Fin s → Dual F (D → F)) (c : Fin t → Dual F (E → F))
    (sep : ∀ M ∈ W, (∀ i, rowOutput (r i) (compressPair L R (C M)) = 0) →
      (∀ j, colOutput (c j) (compressPair L R (C M)) = 0) → M = 0) :
    Detects (W.map C) (fun i => (r i).comp L) (fun j => (c j).comp R) ∧ Set.InjOn C W := by
  have lift (M) (hm : M ∈ W) (hr : ∀ i, rowOutput ((r i).comp L) (C M) = 0)
      (hc : ∀ j, colOutput ((c j).comp R) (C M) = 0) : M = 0 := by
    apply sep M hm
    · intro i
      rw [rowOutput_compressPair, hr, map_zero]
    · intro j
      rw [colOutput_compressPair, hc, map_zero]
  constructor
  · rintro _ ⟨M,hm,rfl⟩ hr hc
    rw [lift M hm hr hc, map_zero]
  · intro M hm N hn eq
    have z : C (M-N) = 0 := by rw [map_sub, eq, sub_self]
    exact sub_eq_zero.mp (lift _ (W.sub_mem hm hn)
      (fun i => by rw [z, map_zero]) (fun j => by rw [z, map_zero]))

section Family
variable [Fintype X] [Fintype Y] [Finite J]

/-- The initial cross works simultaneously, regardless of the extra readings
chosen separately for each space, even after the common maps have been fixed. -/
theorem common_stacked_tests (B : Subfield F) [Infinite B]
    (W : J → Submodule F (X → Y → F)) (s t : J → ℕ)
    (dim : ∀ j, finrank F (W j) ≤ q) (tests : ∀ j, HasTests (W j) (s j) (t j)) :
    ∃ (P : (X → F) →ₗ[F] (Fin q → F)) (Q : (Y → F) →ₗ[F] (Fin q → F)),
      (∀ u : X → F, (∀ x, u x ∈ B) → ∀ i, P u i ∈ B) ∧
      (∀ v : Y → F, (∀ y, v y ∈ B) → ∀ i, Q v i ∈ B) ∧
      ∀ j (D E : Type) [Fintype D] (A : (X → F) →ₗ[F] (D → F))
        (H : (Y → F) →ₗ[F] (E → F)),
        let C := compressPair (stack P A) (stack Q H)
        Detects ((W j).map C) (initialBlock D q (s j)) (initialBlock E q (t j)) ∧
          Set.InjOn C (W j) := by
  obtain ⟨P,Q,hP,hQ,h⟩ := common_profile B W s t dim
  refine ⟨P,Q,hP,hQ,?_⟩
  intro j D E _ A H C
  obtain ⟨r,c,det⟩ := tests j
  have rank := (faithful (W j) (readings r c)).mp (by
    intro M hm z
    exact det M hm (fun i => congrFun (congrArg Prod.fst z) i)
      (fun k => congrFun (congrArg Prod.snd z) k))
  have sep := (faithful (W j) ((sample (cross q (s j) (t j))).comp (compressPair P Q))).mpr
    (rank.trans ((h j).2 ⟨r,c,rfl⟩))
  apply transfer (W j) C firstBlock firstBlock (initial q (s j)) (initial q (t j))
  intro M hm hr hc
  exact sep M hm (cross_zero (compressPair P Q M) hr hc)
end Family

section Change
variable [Fintype X] [Fintype U] {W : Submodule F (X → Y → F)}

/-- Only the actual columns and rows need to be recovered. -/
theorem HasTests.of_retractions (tests : HasTests W s t)
    (A : (X → F) →ₗ[F] (U → F)) (B : (Y → F) →ₗ[F] (V → F))
    (L : (U → F) →ₗ[F] (X → F)) (R : (V → F) →ₗ[F] (Y → F))
    (left : ∀ M ∈ W, ∀ y, L (A (fun x => M x y)) = fun x => M x y)
    (right : ∀ M ∈ W, ∀ x, R (B (M x)) = M x) :
    HasTests (W.map (compressPair A B)) s t ∧ Set.InjOn (compressPair A B) W := by
  obtain ⟨r,c,det⟩ := tests
  have back (M) (hm : M ∈ W) : compressPair L R (compressPair A B M) = M := by
    funext x
    change R (rowOutput ((LinearMap.proj x).comp L) (compressPair A B M)) = M x
    rw [rowOutput_compressPair]
    have eq : rowOutput (((LinearMap.proj x).comp L).comp A) M = M x :=
      funext fun y => congrFun (left M hm y) x
    rw [eq, right M hm]
  obtain ⟨d,inj⟩ := transfer W (compressPair A B) L R r c (by
    intro M hm hr hc
    rw [back M hm] at hr hc
    exact det M hm hr hc)
  exact ⟨⟨_,_,d⟩,inj⟩

omit [Fintype X] [Fintype U] in
private theorem retract (S : Submodule F (X → F)) (A : (X → F) →ₗ[F] (U → F))
    (inj : Set.InjOn A S) : ∃ L : (U → F) →ₗ[F] (X → F), ∀ v ∈ S, L (A v) = v := by
  obtain ⟨L,hL⟩ := (A.domRestrict S).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (LinearMap.injective_domRestrict_iff.mpr
      (LinearMap.disjoint_ker_iff_injOn.mpr inj)))
  refine ⟨S.subtype.comp L,fun v hv => ?_⟩
  exact congrArg S.subtype (DFunLike.congr_fun hL (⟨v,hv⟩ : S))

theorem HasTests.of_injOn (tests : HasTests W s t)
    (A : (X → F) →ₗ[F] (U → F)) (B : (Y → F) →ₗ[F] (V → F))
    (ha : Set.InjOn A (columns W)) (hb : Set.InjOn B (rows W)) :
    HasTests (W.map (compressPair A B)) s t ∧ Set.InjOn (compressPair A B) W := by
  obtain ⟨L,hL⟩ := retract _ A ha
  obtain ⟨R,hR⟩ := retract _ B hb
  exact tests.of_retractions A B L R
    (fun M hm y => hL _ (subset_span ⟨(⟨M,hm⟩,y),rfl⟩))
    (fun M hm x => hR _ (subset_span ⟨(⟨M,hm⟩,x),rfl⟩))
end Change

#check common_stacked_tests
#print axioms common_stacked_tests
#check HasTests.of_retractions
#print axioms HasTests.of_retractions
#check HasTests.of_injOn
#print axioms HasTests.of_injOn
end SliceCore.Block.JointKernel
