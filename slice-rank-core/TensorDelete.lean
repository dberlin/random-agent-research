module

public import TensorTransport
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Deleting one original coordinate and lifting prescribed projected flags. -/
@[expose] public section
noncomputable section
namespace SliceCore.TwoFlags
open Classical Module Submodule Finset

variable {F X J : Type*} [Field F]

/-- Coordinate restriction, in the form used by the action on tables. -/
abbrev deleteCoord (F : Type*) [Field F] (e : X) :
    (X → F) →ₗ[F] ({x : X // x ≠ e} → F) :=
  LinearMap.funLeft F F Subtype.val

/-- Insert the deleted entry without changing the other labels. -/
def insertCoord {V : Type*} (e : X) (z : V) (u : {x : X // x ≠ e} → V) (x : X) : V :=
  if h : x = e then z else u ⟨x, h⟩

@[simp] theorem insertCoord_self {V : Type*} (e : X) (z : V) (u : {x : X // x ≠ e} → V) :
    insertCoord e z u e = z := by simp [insertCoord]

@[simp] theorem insertCoord_val {V : Type*} (e : X) (z : V) (u : {x : X // x ≠ e} → V)
    (j : {x : X // x ≠ e}) : insertCoord e z u j = u j := by simp [insertCoord, j.property]

variable [Fintype X] {a : Basis J F (X → F)} {w : J → ℝ} {e : X} {d : ℝ}

/-- The flag level of an original coordinate vector (not a basis label). -/
structure CoordLevel (a : Basis J F (X → F)) (w : J → ℝ) (e : X) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  mem_iff : ∀ t, 0 < t → (Pi.basisFun F X e ∈ levelSpan F a w t ↔ t ≤ d)

theorem exists_coordLevel [Fintype J] (a : Basis J F (X → F)) (w : J → ℝ) (e : X) :
    ∃ d, CoordLevel a w e d := by
  obtain ⟨d, hd, he⟩ := exists_level F a w ((Pi.basisFun F X).ne_zero e)
  exact ⟨d, hd, he⟩

/-- Some original coordinate has level exactly the least basis weight:
the corresponding dual basis functional cannot vanish on every unit vector. -/
theorem exists_min_coordLevel [Fintype J] [Nonempty X] (a : Basis J F (X → F))
    (hw : ∀ j, 0 ≤ w j) : ∃ e d, CoordLevel a w e d ∧ ∀ j, d ≤ w j := by
  have : Nonempty J := Nonempty.map (a.indexEquiv (Pi.basisFun F X)).symm ‹Nonempty X›
  obtain ⟨i, _, hi⟩ := univ.exists_min_image w univ_nonempty
  have h : ∃ e, a.repr (Pi.basisFun F X e) i ≠ 0 := by
    by_contra! hn
    have he : a.coord i = 0 := (Pi.basisFun F X).ext hn
    have hz := DFunLike.congr_fun he (a i)
    simp [Basis.coord_apply] at hz
  obtain ⟨e, he⟩ := h
  refine ⟨e, w i, ⟨hw i, fun t _ => ?_⟩, fun j => hi j (mem_univ _)⟩
  rw [levelSpan, a.mem_span_image]
  exact ⟨fun hs => hs (Finsupp.mem_support_iff.mpr he),
    fun ht j _ => ht.trans (hi j (mem_univ _))⟩

theorem exists_coordLevel_le_average [Fintype J] [Nonempty X] (a : Basis J F (X → F))
    (hw : ∀ j, 0 ≤ w j) :
    ∃ e d, CoordLevel a w e d ∧ d ≤ (∑ j, w j) / Fintype.card X := by
  obtain ⟨e, d, he, hd⟩ := exists_min_coordLevel a hw
  refine ⟨e, d, he, (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr ?_⟩
  have hc := Fintype.card_congr (a.indexEquiv (Pi.basisFun F X))
  simpa only [sum_const, card_univ, nsmul_eq_mul, hc, mul_comm] using
    (sum_le_sum (s := univ) fun j _ => hd j)

@[simp] theorem deleteCoord_unit (F : Type*) [Field F] (e : X) :
    deleteCoord F e (Pi.basisFun F X e) = 0 := by
  funext j
  change Pi.basisFun F X e j = 0
  rw [Pi.basisFun_apply, Pi.single_eq_of_ne j.property]

private theorem eq_of_deleteCoord {U W : Submodule F (X → F)} (le : U ≤ W)
    (proj : W.map (deleteCoord F e) ≤ U.map (deleteCoord F e))
    (unit : Pi.basisFun F X e ∈ W → Pi.basisFun F X e ∈ U) : U = W := by
  refine le_antisymm le fun x hx => ?_
  obtain ⟨y, hy, eq⟩ := mem_map.mp (proj (mem_map.mpr ⟨x, hx, rfl⟩))
  have h : x - y = (x e - y e) • Pi.basisFun F X e := by
    funext j
    by_cases hj : j = e
    · subst j; simp [Pi.basisFun_apply]
    have he : y j = x j := congrFun eq ⟨j, hj⟩
    simp [Pi.basisFun_apply, Pi.single_eq_of_ne hj, he]
  have hsub : x - y ∈ U := by
    rw [h]
    by_cases hn : x e - y e = 0
    · simp [hn]
    apply U.smul_mem _ (unit ((W.smul_mem_iff hn).mp ?_))
    rw [← h]
    exact W.sub_mem hx (le hy)
  exact (sub_add_cancel x y) ▸ U.add_mem hsub hy

private theorem level_zero {V K : Type*} [AddCommGroup V] [Module F V]
    (b : Basis K F V) {u : K → ℝ} (hu : ∀ j, 0 ≤ u j) : levelSpan F b u 0 = ⊤ := by
  have h : {j | 0 ≤ u j} = Set.univ := Set.eq_univ_of_forall hu
  rw [levelSpan, h, Set.image_univ, b.span_eq]

variable {b : Basis {x : X // x ≠ e} F ({x : X // x ≠ e} → F)}
  {u : {x : X // x ≠ e} → ℝ}

/-- Lift any prescribed transported basis, including the vectors of weight zero.
The new basis uses the original alphabet and the weights are specified pointwise. -/
theorem CoordLevel.lift (hd : CoordLevel a w e d) (hw : ∀ j, 0 ≤ w j)
    (hb : Transport (deleteCoord F e ∘ a) w b u) :
    ∃ c : Basis X F (X → F), Transport a w c (insertCoord e d u) ∧
      c e = Pi.basisFun F X e ∧ ∀ j : {x : X // x ≠ e}, deleteCoord F e (c j) = b j := by
  have image (t : ℝ) (ht : 0 ≤ t) :
      (levelSpan F a w t).map (deleteCoord F e) = levelSpan F b u t := by
    rcases ht.eq_or_lt with rfl | hp
    · rw [level_zero a hw, level_zero b hb.nonneg, Submodule.map_top, LinearMap.range_eq_top]
      exact LinearMap.funLeft_surjective_of_injective F F _ Subtype.val_injective
    rw [map_levelSpan, hb.span_eq t hp]
  have mem (t : ℝ) (ht : 0 ≤ t) : Pi.basisFun F X e ∈ levelSpan F a w t ↔ t ≤ d := by
    rcases ht.eq_or_lt with rfl | hp
    · rw [level_zero a hw]; exact iff_of_true mem_top hd.nonneg
    exact hd.mem_iff t hp
  have lifts (j : {x : X // x ≠ e}) :
      ∃ y ∈ levelSpan F a w (u j), deleteCoord F e y = b j := by
    rw [← Submodule.mem_map, image _ (hb.nonneg j)]
    exact subset_span ⟨j, le_refl (u j), rfl⟩
  choose v hv proj using lifts
  let c := insertCoord e (Pi.basisFun F X e) v
  let z := insertCoord e d u
  have hn : ∀ x, 0 ≤ z x := by
    intro x
    unfold z insertCoord
    split
    · exact hd.nonneg
    · exact hb.nonneg _
  have spans (t : ℝ) (ht : 0 ≤ t) : levelSpan F c z t = levelSpan F a w t := by
    apply eq_of_deleteCoord (e := e)
    · apply span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      change t ≤ z x at hx
      by_cases h : x = e
      · subst x; simpa [c] using (mem t ht).mpr (by simpa [z] using hx)
      have le : t ≤ u ⟨x, h⟩ := by simpa [z, insertCoord, h] using hx
      simpa [c, insertCoord, h] using levelSpan_antitone a w le (hv ⟨x, h⟩)
    · rw [image t ht]
      apply span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      exact mem_map.mpr ⟨c j, subset_span ⟨j.val, show t ≤ z j by simpa [z] using hj, rfl⟩,
        by simpa [c] using proj j⟩
    · intro he
      exact subset_span ⟨e, show t ≤ z e by simpa [z] using (mem t ht).mp he,
        by simp [c]⟩
  have top : ⊤ ≤ span F (Set.range c) := by
    have eq := spans 0 le_rfl
    have all : {x | 0 ≤ z x} = Set.univ := Set.eq_univ_of_forall hn
    rw [level_zero a hw, levelSpan, all, Set.image_univ] at eq
    exact eq.ge
  refine ⟨basisOfTopLeSpanOfCardEqFinrank c top (finrank_pi F).symm, ?_⟩
  refine ⟨⟨hn, fun t ht => ?_⟩, ?_⟩
  · rw [coe_basisOfTopLeSpanOfCardEqFinrank]
    exact spans t ht.le
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  exact ⟨by simp [c], fun j => by simpa [c] using proj j⟩

/-- In the lifted basis restriction simply forgets the deleted coefficient. -/
theorem repr_deleteCoord {c : Basis X F (X → F)} (he : c e = Pi.basisFun F X e)
    (hp : ∀ j : {x : X // x ≠ e}, deleteCoord F e (c j) = b j)
    (v : X → F) (j : {x : X // x ≠ e}) :
    b.repr (deleteCoord F e v) j = c.repr v j := by
  have eq : (b.coord j).comp (deleteCoord F e) = c.coord j := by
    apply c.ext
    intro x
    rw [LinearMap.comp_apply]
    by_cases h : x = e
    · subst x
      rw [he, deleteCoord_unit, map_zero, ← he]
      simp [Basis.coord_apply, Ne.symm j.property]
    rw [hp ⟨x, h⟩]
    simp [Basis.coord_apply, Finsupp.single_apply, Subtype.ext_iff]
  exact DFunLike.congr_fun eq v

/-- Split a separable axis cost into the deleted and retained contributions. -/
theorem sum_insertCoord (e : X) (d : ℝ) (u : {x : X // x ≠ e} → ℝ) (g : ℝ → ℝ) :
    ∑ x, g (insertCoord e d u x) = g d + ∑ j, g (u j) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ e]
  simp

end SliceCore.TwoFlags

namespace SliceCore.TensorTransport
open Classical Module Finset TwoFlags

/-- If the axis coordinate functionals agree on the retained labels, the
coefficient table of the image is exactly the corresponding subtable. -/
theorem coeff_restrict {I F : Type*} [Fintype I] [Field F] {X Y : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (c : ∀ i, Basis (X i) F (X i → F)) (b : ∀ i, Basis (Y i) F (Y i → F))
    (f : ∀ i, Y i → X i) (T : (∀ i, X i) → F)
    (hp : ∀ i v y, (b i).repr (LinearMap.funLeft F F (f i) v) y = (c i).repr v (f i y))
    (k : ∀ i, Y i) :
    coeff b (act (fun i => LinearMap.funLeft F F (f i)) T) k =
      coeff c T (fun i => f i (k i)) := by
  rw [coeff_act c]
  simp_rw [hp, Basis.repr_self]
  rw [Fintype.sum_eq_single (fun i => f i (k i))]
  · simp
  intro j hj
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hj
  rw [prod_eq_zero (mem_univ i) (by rw [Finsupp.single_apply, ite_eq_right hi]), mul_zero]

section Axis
universe u
variable {A : Type u} {F : Type*} [Field F]

/-- Internal labels for the common basis: an unchanged axis uses its
original alphabet, so the unchanged-axis lift is literally the identity. -/
private def Residue : Option A → Type u
  | none => A
  | some x => {y : A // y ≠ x}

private instance [Fintype A] (p : Option A) : Fintype (Residue p) := by
  cases p with
  | none => exact inferInstanceAs (Fintype A)
  | some x => exact inferInstanceAs (Fintype {y : A // y ≠ x})

private def incl : (p : Option A) → Residue p → A
  | none => id
  | some _ => Subtype.val

private theorem incl_ne (p : Option A) (y : Residue p) : p ≠ some (incl p y) := by
  cases p with
  | none => simp
  | some _ => exact fun h => y.property (Option.some.inj h).symm

private theorem incl_surj (p : Option A) (y : A) (h : p ≠ some y) :
    ∃ z, incl p z = y := by
  cases p with
  | none => exact ⟨y, rfl⟩
  | some _ => exact ⟨⟨y, fun e => h (congrArg some e.symm)⟩, rfl⟩

/-- Lift the projected flag and extend the competitor's weights by zero.
The two sets of weights live on the same lifted basis. -/
private theorem lift_axis [Fintype A] (p : Option A)
    (a : Basis A F (A → F)) (w : A → ℝ) (hw : ∀ y, 0 ≤ w y) (d : ℝ)
    (hd : ∀ x, p = some x → CoordLevel a w x d)
    (b : Basis (Residue p) F (Residue p → F)) (u v : Residue p → ℝ)
    (hb : Transport (LinearMap.funLeft F F (incl p) ∘ a) w b u) :
    ∃ (c : Basis A F (A → F)) (z r : A → ℝ), Transport a w c z ∧
      (∀ x, p = some x → z x = d) ∧
      (∀ f y, b.repr (LinearMap.funLeft F F (incl p) f) y = c.repr f (incl p y)) ∧
      (∀ y, r (incl p y) = v y) ∧ (∑ x, r x ^ 2) = ∑ y, v y ^ 2 := by
  cases p with
  | none => exact ⟨b, u, v, hb, by simp, fun _ _ => rfl, fun _ => rfl, rfl⟩
  | some x =>
    obtain ⟨c, hc, hx, hp⟩ := (hd x rfl).lift hw (b := b) (u := u) hb
    refine ⟨c, insertCoord x d u, insertCoord x 0 v, hc, ?_, repr_deleteCoord hx hp,
      fun y => insertCoord_val x 0 v y, ?_⟩
    · rintro y h
      rw [← Option.some.inj h]
      exact insertCoord_self x d u
    exact (sum_insertCoord x 0 v (fun t => t ^ 2)).trans (by simp; rfl)

end Axis

variable {I F : Type*} [Fintype I] [Field F] {X : I → Type*} [∀ i, Fintype (X i)]

/-- Mark just the original coordinate `x` on side `i`. -/
def cut (i : I) (x : X i) : ∀ k, Option (X k) :=
  Function.update (fun _ => none) i (some x)

/-- The full subtype on every other side and the complement of `x` on side `i`. -/
abbrev Retained (i : I) (x : X i) (k : I) := {y : X k // cut i x k ≠ some y}

def deleteTable (T : (∀ k, X k) → F) (i : I) (x : X i)
    (j : ∀ k, Retained i x k) : F := T (fun k => (j k).val)

/-- Choose an original coordinate before the basis and cover of the
restricted tensor. The estimate holds even when either support is empty. -/
theorem exists_coordinate_deletion
    (a : ∀ k, Basis (X k) F (X k → F)) (T : (∀ k, X k) → F) {w : ∀ k, X k → ℝ}
    (hw : Covers a T w 1)
    (hm : ∀ (c : ∀ k, Basis (X k) F (X k → F)) u, Covers c T u 1 →
      cost (fun t => t ^ 2) w ≤ cost (fun t => t ^ 2) u)
    (i : I) [Nonempty (X i)] :
    ∃ x : X i, ∀ (b : ∀ k, Basis (Retained i x k) F (Retained i x k → F)) v,
      Covers b (deleteTable T i x) v 1 →
      cost (fun t => t ^ 2) w - cost (fun t => t ^ 2) v ≤
        (Fintype.card I : ℝ) * (cost (fun t => t ^ 2) w / Fintype.card (X i)) ^ 2 := by
  let : Nonempty I := ⟨i⟩
  obtain ⟨x, d, hd, hle⟩ := exists_coordLevel_le_average (a i) (w := w i) (hw.1 i)
  rw [minimum_axis_sum a T hw (hm a) i] at hle
  refine ⟨x, fun b v hv => ?_⟩
  let p := cut i x
  have pi : p i = some x := Function.update_self _ _ _
  have hlevel (k : I) (y : X k) (hy : p k = some y) : CoordLevel (a k) (w k) y d := by
    by_cases h : k = i
    · subst k
      rw [← Option.some.inj (pi.symm.trans hy)]
      exact hd
    simp [p, cut, Function.update_of_ne h] at hy
  let f (k : I) := incl (p k)
  let g (k : I) (y : Residue (p k)) : Retained i x k := ⟨f k y, incl_ne _ y⟩
  have eq : act (fun k => LinearMap.funLeft F F (f k)) T =
      act (fun k => LinearMap.funLeft F F (g k)) (deleteTable T i x) := by
    rw [act_funLeft, act_funLeft]
    rfl
  obtain ⟨b', u, v', hu, hv', _, hcov⟩ :=
    hw.common hv eq (fun k => Pi.basisFun F (Residue (p k)))
  choose c z r hz hz' hp hr he using fun k =>
    lift_axis (p k) (a k) (w k) (hw.1 k) d (hlevel k) (b' k) (u k) (v' k) (hu k)
  have hc := hw.changeBasis hz
  have hzCost : cost (fun t => t ^ 2) z = cost (fun t => t ^ 2) w :=
    Along.cost_eq (a := a) (b := c) hz hw.1 _ (by simp) (fun _ _ => sq_nonneg _)
  have hrCost : cost (fun t => t ^ 2) r ≤ cost (fun t => t ^ 2) v := by
    calc
      _ = cost (fun t => t ^ 2) v' := sum_congr rfl fun k _ => he k
      _ ≤ _ := (hv'.cost_le hv.1 _ (by simp) (fun _ _ => sq_nonneg _)).trans
        (surviving_le _ _ _ hv.1 (fun _ _ => sq_nonneg _))
  have havoid (j : ∀ k, X k) (hj : coeff c T j ≠ 0) (hne : j i ≠ x) :
      1 ≤ ∑ k, r k (j k) := by
    have h (k : I) : p k ≠ some (j k) := by
      by_cases hki : k = i
      · subst k
        exact fun e => hne (Option.some.inj (e.symm.trans pi))
      simp [p, cut, Function.update_of_ne hki]
    choose y hy using fun k => incl_surj (p k) (j k) (h k)
    have ey : (fun k => f k (y k)) = j := funext hy
    have hmem := hcov.2 y (by rw [coeff_restrict c b' f T hp, ey]; exact hj)
    exact hmem.trans_eq (sum_congr rfl fun k _ => (hr k (y k)).symm.trans (congrArg (r k) (hy k)))
  have hmin : ∀ u, Covers c T u 1 → cost (fun t => t ^ 2) z ≤ cost (fun t => t ^ 2) u :=
    fun u h => hzCost.trans_le (hm c u h)
  have hloss := deletion_le c T hc hmin i x havoid
  rw [hzCost, hz' i x pi] at hloss
  exact (sub_le_sub_left hrCost _).trans (hloss.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.nonneg hle 2) (Nat.cast_nonneg _)))

end SliceCore.TensorTransport
