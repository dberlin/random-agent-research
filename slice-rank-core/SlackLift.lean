module

public import SlackPair

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Module Submodule

variable {K X Y Z : Type} [Field K]

/-- Choose representatives for the image of the composite quotient. -/
private theorem representatives (U : Submodule K (X → K)) {p : Z → X}
    (hp : Function.Surjective p) (A : Module.End K (Z → K))
    (ha : LinearMap.ker A = U.map (LinearMap.funLeft K K p)) :
    let C := A.comp (LinearMap.funLeft K K p)
    ∃ L : (Z → K) →ₗ[K] (X → K), LinearMap.ker (L.comp C) = U ∧
      ∀ v, C (L (C v)) = C v := by
  intro C
  obtain ⟨S,hS⟩ := C.rangeRestrict.exists_rightInverse_of_surjective C.range_rangeRestrict
  obtain ⟨L,hL⟩ := S.exists_extend
  have back (v) : C (L (C v)) = C v := by
    have eq : L (C v) = S (C.rangeRestrict v) := DFunLike.congr_fun hL (C.rangeRestrict v)
    rw [eq]
    exact congrArg Subtype.val (DFunLike.congr_fun hS (C.rangeRestrict v))
  refine ⟨L, ?_, back⟩
  ext v
  have zero : C v = 0 ↔ v ∈ U := by
    change A (LinearMap.funLeft K K p v) = 0 ↔ _
    rw [← LinearMap.mem_ker, ha]
    constructor
    · rintro ⟨w,hw,eq⟩
      exact (show w = v from hp.injective_comp_right eq) ▸ hw
    · exact fun hv => mem_map_of_mem hv
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← zero]
  exact ⟨fun h => by rw [← back v, h, map_zero], fun h => by rw [h, map_zero]⟩

variable [Fintype X] [Fintype Y] [Fintype Z]

/-- A single pair of original quotients controls dimension and all test budgets
for the given quotients after pulling back the two axes. -/
private theorem lift_quotients (W : Submodule K (X → Y → K))
    (U : Submodule K (X → K)) (V : Submodule K (Y → K)) {p : Z → X} {r : Z → Y}
    (hp : Function.Surjective p) (hr : Function.Surjective r) (A D : Module.End K (Z → K))
    (ha : LinearMap.ker A = U.map (LinearMap.funLeft K K p))
    (hd : LinearMap.ker D = V.map (LinearMap.funLeft K K r)) :
    let T := (W.map (compressPair (LinearMap.funLeft K K p) (LinearMap.funLeft K K r))).map
      (compressPair A D)
    ∃ (P : Module.End K (X → K)) (Q : Module.End K (Y → K)),
      LinearMap.ker P = U ∧ LinearMap.ker Q = V ∧
      finrank K T ≤ finrank K (W.map (compressPair P Q)) ∧
      ∀ s t, HasTests (W.map (compressPair P Q)) s t → HasTests T s t := by
  intro T
  obtain ⟨L,hP,hL⟩ := representatives U hp A ha
  obtain ⟨R,hQ,hR⟩ := representatives V hr D hd
  let B := A.comp (LinearMap.funLeft K K p)
  let C := D.comp (LinearMap.funLeft K K r)
  let P := L.comp B
  let Q := R.comp C
  have left (v) : B (P v) = B v := hL v
  have right (v) : C (Q v) = C v := hR v
  have eq (M : X → Y → K) :
      compressPair B C (compressPair P Q M) = compressPair A D
        (compressPair (LinearMap.funLeft K K p) (LinearMap.funLeft K K r) M) := by
    funext z
    change C (rowOutput ((LinearMap.proj z).comp B) (compressPair P Q M)) =
      D (rowOutput ((LinearMap.proj z).comp A) _)
    rw [rowOutput_compressPair, rowOutput_compressPair, right]
    exact congrArg C (funext fun y => congrFun (left (fun x => M x y)) z)
  have image : T = (W.map (compressPair P Q)).map (compressPair B C) := by
    ext M
    constructor
    · rintro ⟨_,⟨N,hN,rfl⟩,rfl⟩
      exact ⟨_,mem_map_of_mem hN,eq N⟩
    · rintro ⟨_,⟨N,hN,rfl⟩,rfl⟩
      exact ⟨_,mem_map_of_mem hN,(eq N).symm⟩
  rw [image]
  refine ⟨P,Q,hP,hQ,finrank_map_le _ _,fun s t tests => ?_⟩
  refine (tests.of_retractions B C L R ?_ ?_).1
  · rintro _ ⟨M,_,rfl⟩ y
    change L (B (colOutput (LinearMap.proj y) (compressPair P Q M))) =
      colOutput (LinearMap.proj y) (compressPair P Q M)
    rw [colOutput_compressPair, left]
    rfl
  · rintro _ ⟨M,_,rfl⟩ x
    exact congrArg R (right (rowOutput ((LinearMap.proj x).comp P) M))

/-- Pulling back along surjections preserves a dimension bound and a test budget. -/
theorem lift_tests (W : Submodule K (X → Y → K))
    (U : Submodule K (X → K)) (V : Submodule K (Y → K)) {p : Z → X} {r : Z → Y}
    (hp : Function.Surjective p) (hr : Function.Surjective r) {q s t : ℕ}
    (h : ∀ (P : Module.End K (X → K)) (Q : Module.End K (Y → K)),
      LinearMap.ker P = U → LinearMap.ker Q = V →
      let T := W.map (compressPair P Q)
      finrank K T ≤ q ∧ HasTests T s t)
    (A D : Module.End K (Z → K))
    (ha : LinearMap.ker A = U.map (LinearMap.funLeft K K p))
    (hd : LinearMap.ker D = V.map (LinearMap.funLeft K K r)) :
    let T := (W.map (compressPair (LinearMap.funLeft K K p) (LinearMap.funLeft K K r))).map
      (compressPair A D)
    finrank K T ≤ q ∧ HasTests T s t := by
  obtain ⟨P,Q,hP,hQ,dim,tests⟩ := lift_quotients W U V hp hr A D ha hd
  obtain ⟨bound,det⟩ := h P Q hP hQ
  exact ⟨dim.trans bound,tests s t det⟩

/-- Both conditional prices transfer without requiring either flag for the rank bound. -/
theorem lift_prices (W : Submodule K (X → Y → K))
    (U : Submodule K (X → K)) (V : Submodule K (Y → K)) {p : Z → X} {r : Z → Y}
    (hp : Function.Surjective p) (hr : Function.Surjective r) {q root cols : ℕ}
    {left right : Prop}
    (h : ∀ (P : Module.End K (X → K)) (Q : Module.End K (Y → K)),
      LinearMap.ker P = U → LinearMap.ker Q = V →
      let T := W.map (compressPair P Q)
      finrank K T ≤ q ∧ (left → right → HasTests T root root) ∧ (left → HasTests T 0 cols))
    (A D : Module.End K (Z → K))
    (ha : LinearMap.ker A = U.map (LinearMap.funLeft K K p))
    (hd : LinearMap.ker D = V.map (LinearMap.funLeft K K r)) :
    let T := (W.map (compressPair (LinearMap.funLeft K K p) (LinearMap.funLeft K K r))).map
      (compressPair A D)
    finrank K T ≤ q ∧ (left → right → HasTests T root root) ∧ (left → HasTests T 0 cols) := by
  obtain ⟨P,Q,hP,hQ,dim,tests⟩ := lift_quotients W U V hp hr A D ha hd
  obtain ⟨bound,both,first⟩ := h P Q hP hQ
  exact ⟨dim.trans bound,fun l r => tests _ _ (both l r),fun l => tests _ _ (first l)⟩

#check lift_tests
#print axioms lift_tests
#check lift_prices
#print axioms lift_prices
end SliceCore.Block.JointKernel
