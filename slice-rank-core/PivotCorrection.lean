module

public import QuadraticCore
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport
open Classical Module Finset TwoFlags

variable {F : Type*} [Field F]

section Pivot
variable {X Y J : Type*}

/-- The pivot index need not be a subtype of the intermediate alphabet. -/
def localCorrect {Z : Type*} (r : Y → Z) (P : Finset X) (p : P → Z) (c : Y → P → F) :
    (Z → F) →ₗ[F] (Y → F) where
  toFun f y := f (r y) - ∑ z, c y z * f (p z)
  map_add' f g := by funext y; simp only [Pi.add_apply, mul_add, sum_add_distrib]; abel
  map_smul' a f := by
    funext y
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sub, mul_sum, mul_left_comm a]

def correct (r : Y → X) (P : Finset X) (c : Y → P → F) : (X → F) →ₗ[F] (Y → F) :=
  localCorrect r P Subtype.val c

/-- The available labels are fixed before any later neighbours choose pivots. -/
theorem select_pivots [Fintype X] (U : Submodule F (X → F)) (A : Finset X) :
    ∃ P : Finset X, P ⊆ A ∧ P.card ≤ finrank F U ∧
      ∃ c : X → P → F, ∀ y ∈ A, ∀ f ∈ U, f y = ∑ z, c y z * f z := by
  let e : X → Dual F U := fun x => (LinearMap.proj x).domRestrict U
  obtain ⟨K, a, ha, hs, hl⟩ := exists_linearIndependent' F (fun x : A => e x)
  let _ := Fintype.ofInjective a ha
  let p : K ↪ X := ⟨fun k => a k, Subtype.val_injective.comp ha⟩
  let P := univ.map p
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, _, rfl⟩ := mem_map.mp hx
    exact (a k).property
  · rw [show P = univ.map p from rfl, card_map, card_univ]
    exact hl.fintype_card_le_finrank.trans Subspace.dual_finrank_eq.le
  have aux (y : A) : e y ∈ Submodule.span F (Set.range fun z : P => e z) := by
    have incl : Submodule.span F (Set.range ((fun x : A => e x) ∘ a)) ≤
        Submodule.span F (Set.range fun z : P => e z) := by
      apply Submodule.span_mono
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨p k, mem_map.mpr ⟨k, mem_univ _, rfl⟩⟩, rfl⟩
    rw [hs] at incl
    exact incl (Submodule.subset_span ⟨y, rfl⟩)
  choose c hc using fun y => (Submodule.mem_span_range_iff_exists_fun F).mp (aux y)
  refine ⟨fun y => if h : y ∈ A then c ⟨y,h⟩ else 0, ?_⟩
  intro y hy f hf
  simp only [dite_eq_left hy]
  have eq := DFunLike.congr_fun (hc ⟨y,hy⟩) (⟨f,hf⟩ : U)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at eq
  exact eq.symm

theorem high_pivots [Fintype X] [Fintype J] (b : Basis J F (X → F)) (w : J → ℝ)
    (h : ℝ) (A : Finset X) :
    ∃ P : Finset X, P ⊆ A ∧ P.card ≤ #{j | h ≤ w j} ∧
      ∃ c : X → P → F, ∀ y ∈ A, ∀ f ∈ levelSpan F b w h, f y = ∑ z, c y z * f z := by
  obtain ⟨P, hp, hd, hc⟩ := select_pivots (levelSpan F b w h) A
  exact ⟨P, hp, hd.trans (rank_basis_image b (fun j => h ≤ w j)).le, hc⟩

theorem correct_kills {P A : Finset X} {U : Submodule F (X → F)} {c : X → P → F}
    (hc : ∀ y ∈ A, ∀ f ∈ U, f y = ∑ z, c y z * f z) (r : Y → X) (hr : ∀ y, r y ∈ A) :
    U ≤ LinearMap.ker (correct r P (c ∘ r)) := by
  intro f hf
  apply LinearMap.mem_ker.mpr
  funext y
  exact sub_eq_zero.mpr (hc _ (hr y) f hf)

/-- Factor the same correction through any intermediate box retaining all reads. -/
theorem localCorrect_kills {Z : Type*} {P A : Finset X} {U : Submodule F (X → F)}
    {c : X → P → F} (hc : ∀ y ∈ A, ∀ f ∈ U, f y = ∑ z, c y z * f z)
    (q : Z → X) (r : Y → Z) (p : P → Z) (hr : ∀ y, q (r y) ∈ A) (hp : ∀ z, q (p z) = z) :
    U.map (LinearMap.funLeft F F q) ≤
      LinearMap.ker (localCorrect r P p (c ∘ q ∘ r)) := by
  rintro _ ⟨f, hf, rfl⟩
  apply LinearMap.mem_ker.mpr
  funext y
  change f (q (r y)) - ∑ z, c (q (r y)) z * f (q (p z)) = 0
  simp only [hp, sub_eq_zero]
  exact hc _ (hr y) f hf

end Pivot

section Slices
variable {I : Type*} {X Y : I → Type*}

private theorem telescope (s : Finset I) (a b : ∀ i, Y i → F) :
    ∃ D : I → (∀ i, Y i) → F,
      (∀ i ∈ s, ∀ y y', (∀ j, j ≠ i → y j = y' j) → D i y = D i y') ∧
      ∀ y, (∏ i ∈ s, a i (y i)) - (∏ i ∈ s, b i (y i)) =
        ∑ i ∈ s, (a i (y i) - b i (y i)) * D i y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert k s hk ih =>
    obtain ⟨D, hd, he⟩ := ih
    refine ⟨fun i y => if i = k then ∏ j ∈ s, b j (y j) else a k (y k) * D i y, ?_, ?_⟩
    · intro i hi y y' eq
      by_cases e : i = k
      · subst i
        simp only [ite_true]
        exact prod_congr rfl fun j hj => congrArg (b j) (eq j (ne_of_mem_of_not_mem hj hk))
      · simp only [ite_eq_right e, eq k (Ne.symm e), hd i (mem_of_mem_insert_of_ne hi e) y y' eq]
    · intro y
      simp only [prod_insert hk, sum_insert hk, ite_true]
      have aux : (∑ i ∈ s, (a i (y i) - b i (y i)) *
          (if i = k then ∏ j ∈ s, b j (y j) else a k (y k) * D i y)) =
          a k (y k) * (∑ i ∈ s, (a i (y i) - b i (y i)) * D i y) := by
        rw [mul_sum]
        exact sum_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_of_not_mem hi hk), mul_left_comm]
      rw [aux, ← he y]
      ring

variable [Fintype I] [∀ i, Fintype (X i)]

/-- One slice per tagged pivot. The second factor ignores the indicated axis. -/
theorem correction_slices (r : ∀ i, Y i → X i) (P : ∀ i, Finset (X i))
    (c : ∀ i, Y i → P i → F) (T : (∀ i, X i) → F) :
    ∃ B : ∀ i, P i → (∀ i, Y i) → F,
      (∀ i z y y', (∀ j, j ≠ i → y j = y' j) → B i z y = B i z y') ∧
      ∀ y, T (fun i => r i (y i)) - act (fun i => correct (r i) (P i) (c i)) T y =
        ∑ i, ∑ z : P i, c i (y i) z * B i z y := by
  let v (x : ∀ i, X i) (i : I) := Pi.basisFun F (X i) (x i)
  let L i := correct (r i) (P i) (c i)
  choose D hd he using fun x => telescope univ (fun i => v x i ∘ r i) (fun i => L i (v x i))
  refine ⟨fun i z y => ∑ x, T x * v x i z * D x i y, ?_, ?_⟩
  · intro i z y y' eq
    exact sum_congr rfl fun x _ => by rw [hd x i (mem_univ _) y y' eq]
  · intro y
    change (fun y : ∀ i, Y i => T (fun i => r i (y i))) y - act L T y = _
    rw [← act_funLeft r T]
    change (∑ x, T x * ∏ i, v x i (r i (y i))) - (∑ x, T x * ∏ i, L i (v x i) (y i)) = _
    rw [← sum_sub_distrib]
    have diff (x : ∀ i, X i) (i : I) : v x i (r i (y i)) - L i (v x i) (y i) =
        ∑ z : P i, c i (y i) z * v x i z := sub_sub_cancel _ _
    simp only [← mul_sub, show ∀ x, (∏ i, v x i (r i (y i))) - (∏ i, L i (v x i) (y i)) =
      ∑ i, (v x i (r i (y i)) - L i (v x i) (y i)) * D x i y from fun x => he x y, diff,
      sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring

theorem correction_local {Z : I → Type*} [∀ i, Fintype (Z i)]
    (q : ∀ i, Z i → X i) (r : ∀ i, Y i → Z i) (P : ∀ i, Finset (X i))
    (p : ∀ i, P i → Z i) (hp : ∀ i z, q i (p i z) = z)
    (c : ∀ i, Y i → P i → F) (T : (∀ i, X i) → F) :
    act (fun i => localCorrect (r i) (P i) (p i) (c i)) (fun z => T (fun i => q i (z i))) =
      act (fun i => correct (q i ∘ r i) (P i) (c i)) T := by
  rw [← act_funLeft q T, ← LinearMap.comp_apply, act_comp]
  suffices h : (fun i => (localCorrect (r i) (P i) (p i) (c i)).comp
      (LinearMap.funLeft F F (q i))) = fun i => correct (q i ∘ r i) (P i) (c i) by rw [h]
  funext i
  apply LinearMap.ext
  intro f
  funext y
  change f (q i (r i y)) - ∑ z, c i y z * f (q i (p i z)) =
    f (q i (r i y)) - ∑ z, c i y z * f z
  simp only [hp]

end Slices
end SliceCore.TensorTransport
