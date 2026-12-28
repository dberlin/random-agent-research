module

public import RectBox
public import Tests
public import MinCost

@[expose] public section
noncomputable section
namespace SliceCore
open Classical

variable {I F : Type} [Field F] {k l : ℕ}

/-- A separate injection on each direction suffices, even if some directions
occur in neither list. No enumeration of the direction type is needed. -/
theorem slot_embedding_iff {J K : Type} [Fintype J] [Fintype K] (a : J → I) (b : K → I) :
    (∃ e : J ↪ K, ∀ j, a j = b (e j)) ↔
      ∀ i, Fintype.card {j // a j = i} ≤ Fintype.card {t // b t = i} := by
  constructor
  · rintro ⟨e, he⟩ i
    let f (j : {j // a j = i}) : {t // b t = i} :=
      ⟨e j, (he j).symm.trans j.property⟩
    exact Fintype.card_le_of_injective f fun _ _ h =>
      Subtype.ext (e.injective (congrArg Subtype.val h))
  · intro h
    let f (i : I) := Classical.choice (Function.Embedding.nonempty_of_card_le (h i))
    let g : (Σ i, {j // a j = i}) ↪ Σ i, {t // b t = i} :=
      Function.Embedding.sigmaMap (Function.Embedding.refl I) f
    refine ⟨((Equiv.sigmaFiberEquiv a).symm.toEmbedding.trans g).trans
      (Equiv.sigmaFiberEquiv b).toEmbedding, fun j => ?_⟩
    exact (f (a j) ⟨j, rfl⟩).property.symm

variable {X : I → Type} {T : (∀ i, X i) → F} {a : Fin l → I} {b : Fin k → I}

private theorem eval_factor_at (D : Rect.Decomp T l) (j : Fin l) (i : I)
    (h : D.slot j = i) (x : ∀ i, X i) :
    D.factorsAt i ⟨j, h⟩ (x i) = D.factor j (x (D.slot j)) := by
  subst i
  rfl

/-- Place each original summand at its assigned slot, retaining both factors.
All slots outside the image get two zero factors. This needs no default
letter, default direction or default source slot. -/
theorem Rect.Decomp.pad_slots (D : Rect.Decomp T l) (b : Fin k → I) (e : Fin l ↪ Fin k)
    (dir : ∀ j, D.slot j = b (e j)) :
    ∃ E : Rect.Decomp T k, ∃ h : E.slot = b,
      (∀ j, E.factorsAt (b (e j)) ⟨e j, congrFun h (e j)⟩ =
        D.factorsAt (b (e j)) ⟨j, dir j⟩ ∧ E.rest (e j) = D.rest j) ∧
      ∀ t ∉ Set.range e, E.factor t = 0 ∧ E.rest t = 0 := by
  let src (t : Fin k) (h : t ∈ Set.range e) : {j // D.slot j = b t} :=
    ⟨h.choose, (dir h.choose).trans (congrArg b h.choose_spec)⟩
  let f (t : Fin k) : X (b t) → F :=
    if h : t ∈ Set.range e then D.factorsAt (b t) (src t h) else 0
  let g (t : Fin k) := if h : t ∈ Set.range e then D.rest (src t h).val else 0
  have hit (j : Fin l) : f (e j) = D.factorsAt (b (e j)) ⟨j, dir j⟩ ∧
      g (e j) = D.rest j := by
    have h : e j ∈ Set.range e := ⟨j, rfl⟩
    have hs : src (e j) h = ⟨j, dir j⟩ := Subtype.ext (e.injective h.choose_spec)
    simp only [f, g, dite_eq_left h, hs, and_self]
  have miss (t : Fin k) (h : t ∉ Set.range e) : f t = 0 ∧ g t = 0 :=
    ⟨dite_eq_right h, dite_eq_right h⟩
  have away (t : Fin k) (x y : ∀ i, X i) (same : ∀ i, i ≠ b t → x i = y i) :
      g t x = g t y := by
    by_cases h : t ∈ Set.range e
    · obtain ⟨j, rfl⟩ := h
      rw [(hit j).2]
      apply D.away
      rwa [dir]
    · rw [(miss t h).2]
      rfl
  have total (x : ∀ i, X i) : T x = ∑ t, f t (x (b t)) * g t x := by
    rw [D.eq_sum]
    apply Fintype.sum_of_injective e e.injective
    · intro t h
      rw [(miss t h).1, Pi.zero_apply, zero_mul]
    · intro j
      rw [(hit j).1, (hit j).2, eval_factor_at]
  refine ⟨⟨b, f, g, away, total⟩, rfl, fun j => ⟨?_, (hit j).2⟩, miss⟩
  exact (hit j).1

/-- Padding along any direction-preserving injection, irrespective of order. -/
theorem Rect.Feasible.pad_slots (h : Rect.Feasible T a) (e : Fin l ↪ Fin k)
    (dir : ∀ j, a j = b (e j)) : Rect.Feasible T b := by
  obtain ⟨D, rfl⟩ := h
  obtain ⟨E, he, _⟩ := D.pad_slots b e dir
  exact ⟨E, he⟩

theorem Rect.feasible_reindex (T : (∀ i, X i) → F) (b : Fin k → I) (e : Fin l ≃ Fin k) :
    Rect.Feasible T (b ∘ e) ↔ Rect.Feasible T b := by
  refine ⟨fun h => h.pad_slots e.toEmbedding (fun _ => rfl), fun h => ?_⟩
  exact h.pad_slots e.symm.toEmbedding fun j => congrArg b (e.apply_symm_apply j).symm

/-- The requested list fixes the order exactly, but its multiplicities impose
only upper bounds on the counts of a witnessing decomposition. -/
theorem Rect.feasible_iff_direction_budget (T : (∀ i, X i) → F) (b : Fin k → I) :
    Rect.Feasible T b ↔ ∃ l, ∃ D : Rect.Decomp T l,
      ∀ i, Fintype.card {j // D.slot j = i} ≤ Fintype.card {t // b t = i} := by
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨k, D, fun _ => le_rfl⟩
  · rintro ⟨l, D, h⟩
    obtain ⟨e, he⟩ := (slot_embedding_iff D.slot b).mpr h
    exact Rect.Feasible.pad_slots ⟨D, rfl⟩ e he

theorem Rect.feasible_zero (X : I → Type) (F : Type) [Field F] (b : Fin k → I) :
    Rect.Feasible (0 : (∀ i, X i) → F) b := by
  exact ⟨⟨b, fun _ => 0, fun _ => 0, fun _ _ _ _ => rfl, fun _ => by simp⟩, rfl⟩

theorem Rect.feasible_empty_iff (T : (∀ i, X i) → F) (a : Fin 0 → I) :
    Rect.Feasible T a ↔ T = 0 := by
  constructor
  · rintro ⟨D, _⟩
    funext x
    simpa using D.eq_sum x
  · rintro rfl
    exact Rect.feasible_zero X F a

/-- With no input tuples every direction list is feasible, including the empty list. -/
theorem Rect.feasible_empty_product [IsEmpty (∀ i, X i)] (T : (∀ i, X i) → F) (b : Fin k → I) :
    Rect.Feasible T b := by
  have eq : T = 0 := funext fun x => isEmptyElim x
  rw [eq]
  exact Rect.feasible_zero X F b

/-- Unlike an empty domain, a product indexed by no axes has one tuple.
There are no available directions, so its sole entry must vanish. -/
theorem Rect.feasible_no_axes_iff [IsEmpty I] (T : (∀ i, X i) → F) (b : Fin k → I) :
    Rect.Feasible T b ↔ T (fun i => isEmptyElim i) = 0 := by
  cases k with
  | zero =>
    rw [Rect.feasible_empty_iff]
    constructor
    · rintro rfl
      rfl
    · intro h
      funext x
      exact (congrArg T (show x = (fun i => isEmptyElim i) from
        funext fun i => isEmptyElim i)).trans h
  | succ _ => exact isEmptyElim (b 0)

variable {V : Type} {U : (I → V) → F}

private theorem uniform_slots (U : (I → V) → F) (b : Fin k → I) :
    Feasible U b ↔ Rect.Feasible (A := fun _ => V) U b := by
  constructor <;> rintro ⟨D, rfl⟩ <;> exact ⟨⟨D.slot, D.factor, D.rest, D.away, D.eq_sum⟩, rfl⟩

theorem Feasible.pad_slots (h : Feasible U a) (e : Fin l ↪ Fin k)
    (dir : ∀ j, a j = b (e j)) : Feasible U b :=
  (uniform_slots U b).mpr (((uniform_slots U a).mp h).pad_slots e dir)

theorem feasible_reindex (U : (I → V) → F) (b : Fin k → I) (e : Fin l ≃ Fin k) :
    Feasible U (b ∘ e) ↔ Feasible U b := by
  rw [uniform_slots, uniform_slots, Rect.feasible_reindex]

theorem feasible_iff_direction_budget (U : (I → V) → F) (b : Fin k → I) :
    Feasible U b ↔ ∃ l, ∃ D : Decomp U l,
      ∀ i, Fintype.card {j // D.slot j = i} ≤ Fintype.card {t // b t = i} := by
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨k, D, fun _ => le_rfl⟩
  · rintro ⟨l, D, h⟩
    obtain ⟨e, he⟩ := (slot_embedding_iff D.slot b).mpr h
    exact Feasible.pad_slots ⟨D, rfl⟩ e he

theorem feasible_empty_iff (U : (I → V) → F) (a : Fin 0 → I) : Feasible U a ↔ U = 0 := by
  rw [uniform_slots, Rect.feasible_empty_iff]

theorem feasible_empty_product [IsEmpty (I → V)] (U : (I → V) → F) (b : Fin k → I) :
    Feasible U b :=
  (uniform_slots U b).mpr (Rect.feasible_empty_product U b)

theorem feasible_no_axes_iff [IsEmpty I] (U : (I → V) → F) (b : Fin k → I) :
    Feasible U b ↔ U (fun i => isEmptyElim i) = 0 := by
  rw [uniform_slots, Rect.feasible_no_axes_iff]

#print axioms slot_embedding_iff
#print axioms Rect.Decomp.pad_slots
#print axioms Rect.Feasible.pad_slots
#print axioms Rect.feasible_reindex
#check Rect.feasible_iff_direction_budget
#print axioms Rect.feasible_iff_direction_budget
#print axioms Rect.feasible_zero
#check Rect.feasible_empty_iff
#print axioms Rect.feasible_empty_iff
#print axioms Rect.feasible_empty_product
#print axioms Rect.feasible_no_axes_iff
#print axioms Feasible.pad_slots
#print axioms feasible_reindex
#check feasible_iff_direction_budget
#print axioms feasible_iff_direction_budget
#check feasible_empty_iff
#print axioms feasible_empty_iff
#print axioms feasible_empty_product
#print axioms feasible_no_axes_iff
end SliceCore
