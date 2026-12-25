module

public import Reduction
public import UnorderedGap

@[expose] public section
noncomputable section
namespace Multi.UnorderedGraphTest
open Finset Classical
open Multi.UnorderedGap

-- Keep the equality decision used by `Program` and `Fits` even when the
-- input type is finite; do not reduce pointwise equality of truth tables.
local instance tableEq {D : Type} : DecidableEq (Table D) := inferInstance

/-! ## Section 1: Lifting, Restriction, and Semantic Gate Elimination -/

/-- A truth table is semantically constant if it is identically true or identically false. -/
def IsConst {D : Type} (f : Table D) : Prop :=
  (∀ b r, f b r) ∨ (∀ b r, ¬ f b r)

/-- Restrict a truth table on `D ⊕ E` by fixing all fresh data bits `e : E` to `false`. -/
def restrictFresh {D E : Type} (f : Table (D ⊕ E)) : Table D :=
  fun b r => f b (r.image Sum.inl)

/-- Extend a truth table on `D` to `D ⊕ E`, ignoring all fresh data bits `e : E`. -/
def liftLeft {D E : Type} (f : Table D) : Table (D ⊕ E) :=
  fun b r => f b (r.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h))

/-- Embed a truth table on `F` (with its own guard bit and `F`-bits) into `D ⊕ Option F`,
    mapping its guard bit to `Sum.inr none` and its data bits to `Sum.inr (some i)`,
    completely ignoring the guard bit and `D`-bits of `Table (D ⊕ Option F)`. -/
def liftFresh {D F : Type} (g : Table F) : Table (D ⊕ Option F) :=
  fun _ r =>
    g (Sum.inr none ∈ r)
      (r.preimage (fun i => Sum.inr (some i))
        (Function.Injective.injOn (fun _ _ h => Option.some.inj (Sum.inr.inj h))))

@[simp] theorem restrictFresh_both {D E : Type} (f g : Table (D ⊕ E)) :
    restrictFresh (both f g) = both (restrictFresh f) (restrictFresh g) := rfl

@[simp] theorem restrictFresh_either {D E : Type} (f g : Table (D ⊕ E)) :
    restrictFresh (either f g) = either (restrictFresh f) (restrictFresh g) := rfl

@[simp] theorem restrictFresh_neg {D E : Type} (f : Table (D ⊕ E)) :
    restrictFresh (neg f) = neg (restrictFresh f) := rfl

@[simp] theorem restrictFresh_liftLeft {D E : Type} (f : Table D) :
    restrictFresh (liftLeft (E := E) f) = f := by
  funext b r
  have h : (r.image (Sum.inl (β := E))).preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h) = r := by
    ext d
    simp [mem_image]
  simp [restrictFresh, liftLeft, h]

theorem liftLeft_injective {D E : Type} : Function.Injective (liftLeft (D := D) (E := E)) := by
  intro f₁ f₂ h
  have := congrArg (restrictFresh (E := E)) h
  simpa using this

private theorem mem_preimage_inr_some {D F : Type} (r : Finset (D ⊕ Option F)) (i : F) :
    i ∈ r.preimage (fun j => Sum.inr (some j))
      (fun _ _ _ _ h => Option.some.inj (Sum.inr.inj h)) ↔ Sum.inr (some i) ∈ r :=
  Finset.mem_preimage

theorem restrictFresh_liftFresh_const {D F : Type} (g : Table F) :
    IsConst (restrictFresh (liftFresh (D := D) g)) := by
  have heq : ∀ b (r : Finset D), restrictFresh (liftFresh (D := D) g) b r = g false ∅ := by
    intro b r
    dsimp only [restrictFresh, liftFresh]
    congr 1
    · simp
    · ext i
      rw [Finset.mem_preimage]
      simp
  by_cases h : g false ∅
  · exact Or.inl fun b r => (heq b r).symm ▸ h
  · exact Or.inr fun b r => (heq b r).symm ▸ h

theorem liftFresh_injective {D F : Type} : Function.Injective (liftFresh (D := D) (F := F)) := by
  intro g₁ g₂ h
  funext b r
  let row : Finset (D ⊕ Option F) :=
    (if b then {Sum.inr none} else ∅) ∪ r.image (fun i => Sum.inr (some i))
  have h1 : decide (Sum.inr (none : Option F) ∈ row) = b := by
    cases b <;> simp [row]
  have h2 : row.preimage (fun i => Sum.inr (some i))
      (fun _ _ _ _ h => Option.some.inj (Sum.inr.inj h)) = r := by
    ext i
    rw [mem_preimage_inr_some]
    cases b <;> simp [row]
  have hrow := congrFun (congrFun h false) row
  simp only [liftFresh, h1, h2] at hrow
  exact hrow

theorem liftLeft_free {D E : Type} {f : Table D} (hf : Free f) :
    Free (liftLeft (E := E) f) := by
  rcases hf with rfl | ⟨d, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨Sum.inl d, ?_⟩
    funext b r
    simp [liftLeft, mono]

theorem liftFresh_free {D F : Type} {g : Table F} (hg : Free g) :
    Free (liftFresh (D := D) g) := by
  rcases hg with rfl | ⟨i, rfl⟩
  · refine Or.inr ⟨Sum.inr none, ?_⟩
    funext b r
    simp [liftFresh, guard, mono]
  · refine Or.inr ⟨Sum.inr (some i), ?_⟩
    funext b r
    simp only [liftFresh, mono, singleton_subset_iff]
    exact propext (mem_preimage_inr_some r i)

theorem liftFresh_not_free {D F : Type} {g : Table F} (hg : ¬ Free g) :
    ¬ Free (liftFresh (D := D) g) := by
  intro hfr
  rcases hfr with hguard | ⟨x, hx⟩
  · have htrue := congrFun (congrFun hguard true) ∅
    have hfalse := congrFun (congrFun hguard false) ∅
    simp only [liftFresh, guard] at htrue hfalse
    have h := hfalse.symm.trans htrue
    simp at h
  · cases x with
    | inl d =>
      have h1 := congrFun (congrFun hx false) ∅
      have h2 := congrFun (congrFun hx false) {Sum.inl d}
      have hp1 : (∅ : Finset (D ⊕ Option F)).preimage (fun i => Sum.inr (some i))
          (fun _ _ _ _ h => Option.some.inj (Sum.inr.inj h)) = ∅ := by
        ext i; rw [mem_preimage_inr_some]; simp
      have hp2 : ({Sum.inl d} : Finset (D ⊕ Option F)).preimage (fun i => Sum.inr (some i))
          (fun _ _ _ _ h => Option.some.inj (Sum.inr.inj h)) = ∅ := by
        ext i; rw [mem_preimage_inr_some]; simp
      simp only [liftFresh, mono, hp1, hp2, notMem_empty, mem_singleton,
        singleton_subset_iff, reduceCtorEq] at h1 h2
      have h := h1.symm.trans h2
      simp at h
    | inr o =>
      cases o with
      | none =>
        apply hg
        left
        apply liftFresh_injective (D := D)
        rw [hx]
        funext b r
        simp [liftFresh, guard, mono]
      | some i =>
        apply hg
        right
        refine ⟨i, ?_⟩
        apply liftFresh_injective (D := D)
        rw [hx]
        funext b r
        simp only [liftFresh, mono, singleton_subset_iff]
        exact propext (mem_preimage_inr_some r i).symm

private theorem has_of_subset {U : Type} {W₁ W₂ : Finset (Table U)} {f : Table U}
    (hsub : W₁ ⊆ W₂) (hf : Has W₁ f) : Has W₂ f :=
  hf.elim Or.inl (fun hm => Or.inr (hsub hm))

private theorem step_of_subset {U : Type} {W₁ W₂ : Finset (Table U)} {f : Table U}
    (hsub : W₁ ⊆ W₂) (hs : Step W₁ f) : Step W₂ f := by
  cases hs with
  | conj a b => exact .conj (has_of_subset hsub a) (has_of_subset hsub b)
  | disj a b => exact .disj (has_of_subset hsub a) (has_of_subset hsub b)
  | inv a => exact .inv (has_of_subset hsub a)

/-- Concatenating two straight-line programs preserves `Program`. -/
theorem program_append {U : Type} {l₁ l₂ : List (Table U)}
    (h₁ : Program l₁) (h₂ : Program l₂) : Program (l₂ ++ l₁) := by
  induction h₂ with
  | nil => simpa using h₁
  | @cons l f _ hs ih =>
    have hsub : l.toFinset ⊆ (l ++ l₁).toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      exact List.mem_append_left l₁ hx
    exact .cons ih (step_of_subset hsub hs)

/-- Disjoint (or overlapping) union of two target sets fits in the sum of their budgets. -/
theorem fits_union {U : Type} {T₁ T₂ : Finset (Table U)} {s₁ s₂ : ℕ}
    (h₁ : Fits T₁ s₁) (h₂ : Fits T₂ s₂) : Fits (T₁ ∪ T₂) (s₁ + s₂) := by
  obtain ⟨l₁, hp₁, hlen₁, hcov₁⟩ := h₁
  obtain ⟨l₂, hp₂, hlen₂, hcov₂⟩ := h₂
  refine ⟨l₂ ++ l₁, program_append hp₁ hp₂, ?_, ?_⟩
  · rw [List.length_append]; omega
  · intro f hf
    have hsub₁ : l₁.toFinset ⊆ (l₂ ++ l₁).toFinset := by
      intro x hx; rw [List.mem_toFinset] at hx ⊢; exact List.mem_append_right l₂ hx
    have hsub₂ : l₂.toFinset ⊆ (l₂ ++ l₁).toFinset := by
      intro x hx; rw [List.mem_toFinset] at hx ⊢; exact List.mem_append_left l₁ hx
    rcases mem_union.mp hf with h | h
    · exact has_of_subset hsub₁ (hcov₁ f h)
    · exact has_of_subset hsub₂ (hcov₂ f h)

theorem fits_mono {U : Type} {T : Finset (Table U)} {s₁ s₂ : ℕ}
    (h : Fits T s₁) (hle : s₁ ≤ s₂) : Fits T s₂ := by
  obtain ⟨l, hp, hlen, hcov⟩ := h
  exact ⟨l, hp, hlen.trans hle, hcov⟩

private theorem program_map_hom {U V : Type} (φ : Table U → Table V)
    (hfree : ∀ f, Free f → Free (φ f))
    (hboth : ∀ f g, φ (both f g) = both (φ f) (φ g))
    (heither : ∀ f g, φ (either f g) = either (φ f) (φ g))
    (hneg : ∀ f, φ (neg f) = neg (φ f))
    {l : List (Table U)} (hp : Program l) : Program (l.map φ) := by
  induction hp with
  | nil => exact .nil
  | @cons l f _ hs ih =>
    have hhas : ∀ g, Has l.toFinset g → Has (l.map φ).toFinset (φ g) := by
      intro g hg
      rcases hg with hfr | hm
      · exact Or.inl (hfree g hfr)
      · exact Or.inr (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp hm)))
    have hs' : Step (l.map φ).toFinset (φ f) := by
      cases hs with
      | conj a b => rw [hboth]; exact .conj (hhas _ a) (hhas _ b)
      | disj a b => rw [heither]; exact .disj (hhas _ a) (hhas _ b)
      | inv a => rw [hneg]; exact .inv (hhas _ a)
    exact .cons ih hs'

theorem fits_liftLeft {D E : Type} {T : Finset (Table D)} {s : ℕ} (h : Fits T s) :
    Fits (T.image (liftLeft (E := E))) s := by
  obtain ⟨l, hp, hlen, hcov⟩ := h
  refine ⟨l.map (liftLeft (E := E)),
    program_map_hom liftLeft (fun _ => liftLeft_free) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ => rfl) hp,
    by simpa using hlen, ?_⟩
  intro g hg
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
  rcases hcov f hf with hfr | hm
  · exact Or.inl (liftLeft_free hfr)
  · exact Or.inr (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp hm)))

theorem fits_liftFresh {D F : Type} {T : Finset (Table F)} {s : ℕ} (h : Fits T s) :
    Fits (T.image (liftFresh (D := D))) s := by
  obtain ⟨l, hp, hlen, hcov⟩ := h
  refine ⟨l.map (liftFresh (D := D)),
    program_map_hom liftFresh (fun _ => liftFresh_free) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ => rfl) hp,
    by simpa using hlen, ?_⟩
  intro g hg
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
  rcases hcov f hf with hfr | hm
  · exact Or.inl (liftFresh_free hfr)
  · exact Or.inr (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp hm)))

theorem allGatesSet_liftFresh {D F : Type} {T : Finset (Table F)} {s : ℕ}
    (hT : AllGatesSet T s) : AllGatesSet (T.image (liftFresh (D := D))) s := by
  refine ⟨?_, ?_, fits_liftFresh hT.2.2⟩
  · rw [card_image_of_injective _ liftFresh_injective, hT.1]
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
    exact liftFresh_not_free (hT.2.1 f hf)

private theorem restrictFresh_free_of_nonconst {D E : Type} {g : Table (D ⊕ E)}
    (hfr : Free g) (hnc : ¬ IsConst (restrictFresh g)) : Free (restrictFresh g) := by
  rcases hfr with rfl | ⟨x, rfl⟩
  · exact Or.inl rfl
  · cases x with
    | inl d =>
      refine Or.inr ⟨d, ?_⟩
      funext b r
      simp [restrictFresh, mono, mem_image]
    | inr e =>
      exfalso
      apply hnc
      right
      intro b r
      simp [restrictFresh, mono, mem_image]

/-- Semantic restriction and gate elimination on any straight-line program:
    restricting all fresh inputs `E` to `false` and removing every gate that becomes
    semantically constant (bypassing `AND` with `true` and `OR` with `false`) produces
    a valid program on `D` of length at most the number of semantically nonconstant gates
    in `l`, computing `restrictFresh g` for every wire `g` that remains nonconstant. -/
theorem restrict_program_elim {D E : Type} {l : List (Table (D ⊕ E))} (hp : Program l) :
    ∃ l' : List (Table D),
      Program l' ∧
      l'.length ≤ (l.toFinset.filter fun g => ¬ IsConst (restrictFresh g)).card ∧
      ∀ g, Has l.toFinset g → ¬ IsConst (restrictFresh g) → Has l'.toFinset (restrictFresh g) := by
  induction hp with
  | nil =>
    refine ⟨[], .nil, by simp, fun g hg hnc => ?_⟩
    rcases hg with hfr | hm
    · exact Or.inl (restrictFresh_free_of_nonconst hfr hnc)
    · simp at hm
  | @cons l f _ hs ih =>
    obtain ⟨l', hp', hlen', hcov'⟩ := ih
    have hsub_filter :
        (l.toFinset.filter fun g => ¬ IsConst (restrictFresh g)) ⊆
        ((f :: l).toFinset.filter fun g => ¬ IsConst (restrictFresh g)) := by
      intro x hx
      rw [mem_filter] at hx ⊢
      exact ⟨by simp [hx.1], hx.2⟩
    by_cases hf_const : IsConst (restrictFresh f)
    · refine ⟨l', hp', hlen'.trans (card_le_card hsub_filter), fun g hg hnc => ?_⟩
      rcases hg with hfr | hm
      · exact Or.inl (restrictFresh_free_of_nonconst hfr hnc)
      · rw [List.toFinset_cons, mem_insert] at hm
        rcases hm with rfl | hm'
        · exact absurd hf_const hnc
        · exact hcov' g (Or.inr hm') hnc
    · by_cases hf_has : Has l'.toFinset (restrictFresh f)
      · refine ⟨l', hp', hlen'.trans (card_le_card hsub_filter), fun g hg hnc => ?_⟩
        rcases hg with hfr | hm
        · exact Or.inl (restrictFresh_free_of_nonconst hfr hnc)
        · rw [List.toFinset_cons, mem_insert] at hm
          rcases hm with rfl | hm'
          · exact hf_has
          · exact hcov' g (Or.inr hm') hnc
      · have hf_not_mem : f ∉ l.toFinset := fun hm => hf_has (hcov' f (Or.inr hm) hf_const)
        have hcard_inc :
            ((f :: l).toFinset.filter fun g => ¬ IsConst (restrictFresh g)).card =
            (l.toFinset.filter fun g => ¬ IsConst (restrictFresh g)).card + 1 := by
          have heq :
              ((f :: l).toFinset.filter fun g => ¬ IsConst (restrictFresh g)) =
              insert f (l.toFinset.filter fun g => ¬ IsConst (restrictFresh g)) := by
            ext x
            simp only [List.toFinset_cons, mem_filter, mem_insert]
            constructor
            · rintro ⟨rfl | hx, hnc⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hx, hnc⟩
            · rintro (rfl | ⟨hx, hnc⟩)
              · exact ⟨Or.inl rfl, hf_const⟩
              · exact ⟨Or.inr hx, hnc⟩
          rw [heq, card_insert_of_notMem]
          intro hm
          exact hf_not_mem (mem_filter.mp hm).1
        have hstep' : Step l'.toFinset (restrictFresh f) := by
          cases hs with
          | @conj p q hp_has hq_has =>
            have hp_nc : ¬ IsConst (restrictFresh p) := by
              rintro (hpT | hpF)
              · have heq : restrictFresh (both p q) = restrictFresh q := by
                  funext b r; exact propext ⟨fun h => h.2, fun h => ⟨hpT b r, h⟩⟩
                rw [heq] at hf_const hf_has
                exact hf_has (hcov' q hq_has hf_const)
              · exact hf_const (Or.inr fun b r h => hpF b r h.1)
            have hq_nc : ¬ IsConst (restrictFresh q) := by
              rintro (hqT | hqF)
              · have heq : restrictFresh (both p q) = restrictFresh p := by
                  funext b r; exact propext ⟨fun h => h.1, fun h => ⟨h, hqT b r⟩⟩
                rw [heq] at hf_const hf_has
                exact hf_has (hcov' p hp_has hf_const)
              · exact hf_const (Or.inr fun b r h => hqF b r h.2)
            rw [restrictFresh_both]
            exact .conj (hcov' p hp_has hp_nc) (hcov' q hq_has hq_nc)
          | @disj p q hp_has hq_has =>
            have hp_nc : ¬ IsConst (restrictFresh p) := by
              rintro (hpT | hpF)
              · exact hf_const (Or.inl fun b r => Or.inl (hpT b r))
              · have heq : restrictFresh (either p q) = restrictFresh q := by
                  funext b r; exact propext ⟨fun h => h.resolve_left (hpF b r), Or.inr⟩
                rw [heq] at hf_const hf_has
                exact hf_has (hcov' q hq_has hf_const)
            have hq_nc : ¬ IsConst (restrictFresh q) := by
              rintro (hqT | hqF)
              · exact hf_const (Or.inl fun b r => Or.inr (hqT b r))
              · have heq : restrictFresh (either p q) = restrictFresh p := by
                  funext b r; exact propext ⟨fun h => h.resolve_right (hqF b r), Or.inl⟩
                rw [heq] at hf_const hf_has
                exact hf_has (hcov' p hp_has hf_const)
            rw [restrictFresh_either]
            exact .disj (hcov' p hp_has hp_nc) (hcov' q hq_has hq_nc)
          | @inv p hp_has =>
            have hp_nc : ¬ IsConst (restrictFresh p) := by
              rintro (hpT | hpF)
              · exact hf_const (Or.inr fun b r h => h (hpT b r))
              · exact hf_const (Or.inl fun b r => hpF b r)
            rw [restrictFresh_neg]
            exact .inv (hcov' p hp_has hp_nc)
        refine ⟨restrictFresh f :: l', .cons hp' hstep', ?_, fun g hg hnc => ?_⟩
        · rw [List.length_cons, hcard_inc]; omega
        · rcases hg with hfr | hm
          · exact Or.inl (restrictFresh_free_of_nonconst hfr hnc)
          · rw [List.toFinset_cons, mem_insert] at hm
            rcases hm with rfl | hm'
            · exact Or.inr (List.mem_toFinset.mpr (List.mem_cons_self ..))
            · exact has_of_subset (by simp) (hcov' g (Or.inr hm') hnc)

/-- Semantic restriction / gate-elimination lemma:
    if `l` computes `T_graph.image liftLeft ∪ T_fresh` on `D ⊕ E`, where every function in
    `T_graph` is nonconstant on `D` and `T_fresh` consists of `s` distinct noninput functions
    all restricting to constants when `E` is fixed to `false`, then:
    1. `l` contains at least `s` distinct gates whose restrictions to `D` are constant, and
    2. eliminating all semantically constant gates yields a circuit `l'` on `D` computing
       `T_graph` with `l'.length + s ≤ l.length` (so `l'.length ≤ l.length - s`). -/
theorem restrict_fresh_eliminates_constant_outputs {D E : Type}
    {T_graph : Finset (Table D)} {T_fresh : Finset (Table (D ⊕ E))} {s : ℕ}
    (hgraph_nc : ∀ f ∈ T_graph, ¬ IsConst f)
    (hfresh_card : T_fresh.card = s)
    (hfresh_nf : ∀ g ∈ T_fresh, ¬ Free g)
    (hfresh_const : ∀ g ∈ T_fresh, IsConst (restrictFresh g))
    {l : List (Table (D ⊕ E))} (hp : Program l)
    (hcov : ∀ h ∈ T_graph.image (liftLeft (E := E)) ∪ T_fresh, Has l.toFinset h) :
    s ≤ (l.toFinset.filter fun g => IsConst (restrictFresh g)).card ∧
    ∃ l' : List (Table D),
      Program l' ∧ l'.length + s ≤ l.length ∧ ∀ f ∈ T_graph, Has l'.toFinset f := by
  have hsub_const : T_fresh ⊆ l.toFinset.filter (fun g => IsConst (restrictFresh g)) := by
    intro g hg
    refine mem_filter.mpr ⟨?_, hfresh_const g hg⟩
    rcases hcov g (mem_union_right _ hg) with hfr | hm
    · exact absurd hfr (hfresh_nf g hg)
    · exact hm
  have hs_le_const : s ≤ (l.toFinset.filter fun g => IsConst (restrictFresh g)).card := by
    rw [← hfresh_card]
    exact card_le_card hsub_const
  obtain ⟨l', hp', hlen', hcov'⟩ := restrict_program_elim hp
  have hpart :
      (l.toFinset.filter fun g => IsConst (restrictFresh g)).card +
      (l.toFinset.filter fun g => ¬ IsConst (restrictFresh g)).card = l.toFinset.card :=
    Finset.card_filter_add_card_filter_not _
  have hcard_le : l.toFinset.card ≤ l.length := List.toFinset_card_le l
  refine ⟨hs_le_const, l', hp', by omega, fun f hf => ?_⟩
  have hhas := hcov (liftLeft f) (mem_union_left _ (mem_image_of_mem liftLeft hf))
  have hnc : ¬ IsConst (restrictFresh (liftLeft (E := E) f)) := by
    rw [restrictFresh_liftLeft]
    exact hgraph_nc f hf
  have hres := hcov' (liftLeft f) hhas hnc
  rwa [restrictFresh_liftLeft] at hres

/-- Budget form of `restrict_fresh_eliminates_constant_outputs`. -/
theorem fits_restrict_fresh {D E : Type}
    {T_graph : Finset (Table D)} {T_fresh : Finset (Table (D ⊕ E))} {s B : ℕ}
    (hgraph_nc : ∀ f ∈ T_graph, ¬ IsConst f)
    (hfresh_card : T_fresh.card = s)
    (hfresh_nf : ∀ g ∈ T_fresh, ¬ Free g)
    (hfresh_const : ∀ g ∈ T_fresh, IsConst (restrictFresh g))
    (hfits : Fits (T_graph.image (liftLeft (E := E)) ∪ T_fresh) B) :
    s ≤ B ∧ Fits T_graph (B - s) := by
  obtain ⟨l, hp, hlen, hcov⟩ := hfits
  obtain ⟨_, l', hp', hlen', hcov'⟩ :=
    restrict_fresh_eliminates_constant_outputs hgraph_nc hfresh_card hfresh_nf hfresh_const hp hcov
  exact ⟨by omega, l', hp', by omega, hcov'⟩

/-! ## Section 2: Exact Joint Cost Identity for Graph + Appended Fresh Family -/

/-- Every target in a Section 2 graph instance is semantically nonconstant. -/
theorem targets_nonconst {V D : Type} {S : V → Finset D} {A : Finset (Finset D)}
    {G : Finset (Finset V)} (ha : Dictionary S A) :
    ∀ f ∈ targets S A G, ¬ IsConst f := by
  intro f hf hconst
  rcases mem_union.mp hf with hA | hG
  · obtain ⟨a, haA, rfl⟩ := mem_image.mp hA
    have hne : a.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) (ha.small a haA))
    rcases hconst with hT | hF
    · have hsub : a ⊆ ∅ := hT true ∅
      obtain ⟨d, hd⟩ := hne
      exact notMem_empty d (hsub hd)
    · exact hF true a Subset.rfl
  · obtain ⟨e, _, rfl⟩ := mem_image.mp hG
    rcases hconst with hT | hF
    · exact Bool.false_ne_true (hT false ∅).1
    · exact hF true (e.biUnion S) ⟨rfl, Subset.rfl⟩

/-- Exact joint cost identity for a Section 2 graph instance unioned with an all-gates set
    `T_fresh` of size `s` whose outputs all restrict to constants when `E` is fixed to `false`. -/
theorem appended_graph_joint_cost_budget {V D E : Type}
    {S : V → Finset D} {A : Finset (Finset D)} {G : Finset (Finset V)}
    (hs : Separates S) (hg : Graph G) (ha : Dictionary S A)
    {T_fresh : Finset (Table (D ⊕ E))} {s : ℕ}
    (hT : AllGatesSet T_fresh s)
    (hconst : ∀ g ∈ T_fresh, IsConst (restrictFresh g)) (B : ℕ) :
    Fits ((targets S A G).image (liftLeft (E := E)) ∪ T_fresh) B ↔
      ∃ C : Finset V, Cover G C ∧ s + (A.card + G.card) + C.card ≤ B := by
  constructor
  · intro hfits
    obtain ⟨hsB, hgraph⟩ :=
      fits_restrict_fresh (targets_nonconst ha) hT.1 hT.2.1 hconst hfits
    obtain ⟨C, hC, hsz⟩ := (exact_cost hs hg ha (B - s)).mp hgraph
    exact ⟨C, hC, by omega⟩
  · rintro ⟨C, hC, hsz⟩
    have hgraph : Fits (targets S A G) (A.card + G.card + C.card) :=
      (exact_cost hs hg ha (A.card + G.card + C.card)).mpr ⟨C, hC, le_rfl⟩
    have hunion := fits_union (fits_liftLeft (E := E) hgraph) hT.2.2
    exact fits_mono hunion (by omega)

/-- Exact threshold equivalence at budget `s + m_G + k` (where `m_G = A.card + G.card`):
    appending `T_fresh` preserves the vertex-cover decision `τ(G) ≤ k` identically. -/
theorem appended_graph_joint_cost {V D E : Type}
    {S : V → Finset D} {A : Finset (Finset D)} {G : Finset (Finset V)}
    (hs : Separates S) (hg : Graph G) (ha : Dictionary S A)
    {T_fresh : Finset (Table (D ⊕ E))} {s : ℕ}
    (hT : AllGatesSet T_fresh s)
    (hconst : ∀ g ∈ T_fresh, IsConst (restrictFresh g)) (k : ℕ) :
    Fits ((targets S A G).image (liftLeft (E := E)) ∪ T_fresh) (s + (A.card + G.card) + k) ↔
      ∃ C : Finset V, Cover G C ∧ C.card ≤ k := by
  rw [appended_graph_joint_cost_budget hs hg ha hT hconst]
  constructor
  · rintro ⟨C, hC, hsz⟩; exact ⟨C, hC, by omega⟩
  · rintro ⟨C, hC, hsz⟩; exact ⟨C, hC, by omega⟩

/-- Append a fresh-variable target set `T` on `F` to a fixed graph target set `T_graph` on `D`,
    extending both to the common cube `D ⊕ Option F`. -/
def appendFresh {D F : Type} (T_graph : Finset (Table D)) (T : Finset (Table F)) :
    Finset (Table (D ⊕ Option F)) :=
  T_graph.image (liftLeft (E := Option F)) ∪ T.image (liftFresh (D := D))

/-- For a fixed nonconstant `T_graph`, the appended sets are distinguishable by their
    dependence on the fresh variables (`appendFresh T_graph` is injective). -/
theorem appendFresh_injective {D F : Type} {T_graph : Finset (Table D)}
    (hnc : ∀ f ∈ T_graph, ¬ IsConst f) :
    Function.Injective (appendFresh (F := F) T_graph) := by
  intro T₁ T₂ h
  have hfilt : ∀ T : Finset (Table F),
      (appendFresh T_graph T).filter (fun g => IsConst (restrictFresh g)) =
      T.image (liftFresh (D := D)) := by
    intro T
    ext g
    simp only [appendFresh, mem_filter, mem_union, mem_image]
    constructor
    · rintro ⟨⟨f, hf, rfl⟩ | ⟨u, hu, rfl⟩, hc⟩
      · rw [restrictFresh_liftLeft] at hc
        exact absurd hc (hnc f hf)
      · exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Or.inr ⟨u, hu, rfl⟩, restrictFresh_liftFresh_const u⟩
  have himg : T₁.image (liftFresh (D := D)) = T₂.image (liftFresh (D := D)) := by
    rw [← hfilt T₁, ← hfilt T₂, h]
  ext u
  have hu : liftFresh (D := D) u ∈ T₁.image (liftFresh (D := D)) ↔
      liftFresh (D := D) u ∈ T₂.image (liftFresh (D := D)) := by rw [himg]
  simpa only [mem_image, liftFresh_injective.eq_iff, exists_eq_right] using hu

/-- Exact joint cost identity for `appendFresh (targets S A G) T` with `AllGatesSet T s`. -/
theorem appended_graph_joint_cost_liftFresh {V D F : Type}
    {S : V → Finset D} {A : Finset (Finset D)} {G : Finset (Finset V)}
    (hs : Separates S) (hg : Graph G) (ha : Dictionary S A)
    {T : Finset (Table F)} {s : ℕ} (hT : AllGatesSet T s) (k : ℕ) :
    Fits (appendFresh (targets S A G) T) (s + (A.card + G.card) + k) ↔
      ∃ C : Finset V, Cover G C ∧ C.card ≤ k :=
  appended_graph_joint_cost hs hg ha (allGatesSet_liftFresh hT)
    (fun g hg => by
      obtain ⟨u, _, rfl⟩ := mem_image.mp hg
      exact restrictFresh_liftFresh_const u) k

/-! ## Section 3: Encoding Tail and Lossless Gap on Joint Yes Instances -/

/-- General encoding tail on appended graph instances ("Keeping the graph test"):
    for any fixed `c, ρ, ε` (`0 < ε`), there exist `δ > 0` and `S₀ : ℕ` such that for any
    `s ≥ S₀` and any Section 2 graph instance `(S, A, G)` and threshold `k` with
    `m_G + k ≤ (ε / 2) * s / log s` (where `m_G = A.card + G.card`), appending the Theorem 10
    monotone all-gates family `F_s` on `d₀ + 2 ≤ (1 + ε) log₂(log₂ s)` fresh variables yields
    a nonempty family `F_app` of target sets on `D ⊕ Option (Fin (d₀ + 1))` such that:
    1. Every `X ∈ F_app` satisfies `Fits X (s + m_G + k) ↔ ∃ C, Cover G C ∧ C.card ≤ k`
       (in particular, if `G` has a vertex cover of size `≤ k`, every `X ∈ F_app` is a yes
       instance at budget `s + m_G + k`);
    2. For ANY input type `U` with `Fintype.card U + 1 ≤ δ * s`, ANY scalar encoding `enc`,
       and ANY fibre bound `L ≤ exp (ρ * s + δ * s)` on `F_app`, at budget
       `t = ⌊s + m_G + k + c * s / log s⌋₊`,
       `#{X ∈ F_app | Fits {enc X} t} / |F_app| ≤ exp (-(1 - log 2 - c - ρ) * s + ε * s)`. -/
theorem theorem10_graph_yes_tail {c ρ ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (S₀ : ℕ), 0 < δ ∧ ∀ s : ℕ, S₀ ≤ s →
      ∃ (d₀ : ℕ) (F : Finset (Finset (Table (Fin (d₀ + 1))))),
        F.Nonempty ∧
        (∀ T ∈ F, AllGatesSet T s ∧ ∀ f ∈ T, MonotoneTable f) ∧
        ((d₀ + 2 : ℕ) : ℝ) ≤ (1 + ε) * (Real.log (Real.log (s : ℝ) / Real.log 2) / Real.log 2) ∧
        ∀ {V D : Type} {S : V → Finset D} {A : Finset (Finset D)} {G : Finset (Finset V)},
          Separates S → Graph G → Dictionary S A → ∀ (k : ℕ),
          let mG := A.card + G.card
          ((mG + k : ℕ) : ℝ) ≤ (ε / 2) * (s : ℝ) / Real.log (s : ℝ) →
          let F_app := F.image (appendFresh (targets S A G))
          F_app.Nonempty ∧
          F_app.card = F.card ∧
          (∀ X ∈ F_app, Fits X (s + mG + k) ↔ ∃ C : Finset V, Cover G C ∧ C.card ≤ k) ∧
          ∀ (U : Type) [Fintype U]
            (enc : Finset (Table (D ⊕ Option (Fin (d₀ + 1)))) → Table U) (L : ℝ),
            ((Fintype.card U + 1 : ℕ) : ℝ) ≤ δ * (s : ℝ) →
            (∀ g : Table U, ((F_app.filter fun X => enc X = g).card : ℝ) ≤ L) →
            L ≤ Real.exp (ρ * (s : ℝ) + δ * (s : ℝ)) →
            let t := Nat.floor ((s : ℝ) + (mG : ℝ) + (k : ℝ) + c * (s : ℝ) / Real.log (s : ℝ))
            ((F_app.filter fun X => Fits {enc X} t).card : ℝ) / (F_app.card : ℝ) ≤
              Real.exp (-(1 - Real.log 2 - c - ρ) * (s : ℝ) + ε * (s : ℝ)) := by
  obtain ⟨δ, S₁, hδ, htail⟩ :=
    theorem10_unordered_tail (c := c + ε / 2) (ρ := ρ) (ε := ε / 2) (by positivity)
  refine ⟨δ, max S₁ 16, hδ, fun s hs => ?_⟩
  have hs_S1 : S₁ ≤ s := le_trans (le_max_left _ _) hs
  have hs16 : 16 ≤ s := le_trans (le_max_right _ _) hs
  obtain ⟨d₀, F, hne, hall, hd_bound, _, hbound⟩ := htail s hs_S1
  have hloglog_nn : 0 ≤ Real.log (Real.log (s : ℝ) / Real.log 2) / Real.log 2 := by
    have h1 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 2 ≤ s)
    have h2 : Real.log 2 ≤ Real.log (s : ℝ) := Real.log_le_log (by norm_num) h1
    have h3 : (1 : ℝ) ≤ Real.log (s : ℝ) / Real.log 2 :=
      (one_le_div (Real.log_pos (by norm_num))).mpr h2
    exact div_nonneg (Real.log_nonneg h3) (Real.log_pos (by norm_num)).le
  refine ⟨d₀, F, hne, hall, by nlinarith, ?_⟩
  intro V D S A G hs_sep hg ha k mG hmG_le F_app
  have hinj : Function.Injective (appendFresh (F := Fin (d₀ + 1)) (targets S A G)) :=
    appendFresh_injective (targets_nonconst ha)
  have hcard_app : F_app.card = F.card := card_image_of_injective F hinj
  refine ⟨hne.image _, hcard_app, ?_, ?_⟩
  · intro X hX
    obtain ⟨T, hTF, rfl⟩ := mem_image.mp hX
    exact appended_graph_joint_cost_liftFresh hs_sep hg ha (hall T hTF).1 k
  · intro U _ enc L hu_le hfib hL_le t
    let enc' : Finset (Table (Fin (d₀ + 1))) → Table U :=
      fun T => enc (appendFresh (targets S A G) T)
    have hfib' : ∀ g : Table U, ((F.filter fun T => enc' T = g).card : ℝ) ≤ L := by
      intro g
      have hcard_eq : (F.filter fun T => enc' T = g).card =
          (F_app.filter fun X => enc X = g).card := by
        have hfeq : F_app.filter (fun X => enc X = g) =
            (F.filter fun T => enc' T = g).image (appendFresh (targets S A G)) := by
          ext X
          simp only [F_app, enc', mem_filter, mem_image]
          constructor
          · rintro ⟨⟨T, hT, rfl⟩, he⟩; exact ⟨T, ⟨hT, he⟩, rfl⟩
          · rintro ⟨T, ⟨hT, he⟩, rfl⟩; exact ⟨⟨T, hT, rfl⟩, he⟩
        rw [hfeq, card_image_of_injective _ hinj]
      rw [hcard_eq]
      exact hfib g
    let t' := Nat.floor ((s : ℝ) + (c + ε / 2) * (s : ℝ) / Real.log (s : ℝ))
    have ht_le_t' : t ≤ t' := by
      apply Nat.floor_mono
      have hmG_cast : (mG : ℝ) + (k : ℝ) ≤ (ε / 2) * (s : ℝ) / Real.log (s : ℝ) := by
        simpa [Nat.cast_add] using hmG_le
      have hring : (c + ε / 2) * (s : ℝ) / Real.log (s : ℝ) =
          c * (s : ℝ) / Real.log (s : ℝ) + (ε / 2) * (s : ℝ) / Real.log (s : ℝ) := by ring
      linarith
    have hnum_le : (F_app.filter fun X => Fits {enc X} t).card ≤
        (F.filter fun T => Fits {enc' T} t').card := by
      have hfeq : F_app.filter (fun X => Fits {enc X} t) =
          (F.filter fun T => Fits {enc' T} t).image (appendFresh (targets S A G)) := by
        ext X
        simp only [F_app, enc', mem_filter, mem_image]
        constructor
        · rintro ⟨⟨T, hT, rfl⟩, hf⟩; exact ⟨T, ⟨hT, hf⟩, rfl⟩
        · rintro ⟨T, ⟨hT, hf⟩, rfl⟩; exact ⟨⟨T, hT, rfl⟩, hf⟩
      rw [hfeq, card_image_of_injective _ hinj]
      refine card_le_card fun T hT => ?_
      rw [mem_filter] at hT ⊢
      exact ⟨hT.1, fits_mono hT.2 ht_le_t'⟩
    have hb := hbound U enc' L hu_le hfib' hL_le
    have hF_pos : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
    have hdiv_le :
        ((F_app.filter fun X => Fits {enc X} t).card : ℝ) / (F_app.card : ℝ) ≤
        ((F.filter fun T => Fits {enc' T} t').card : ℝ) / (F.card : ℝ) := by
      rw [hcard_app]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hnum_le) hF_pos.le
    have hexp_eq :
        -(1 - Real.log 2 - (c + ε / 2) - ρ) * (s : ℝ) + (ε / 2) * (s : ℝ) =
        -(1 - Real.log 2 - c - ρ) * (s : ℝ) + ε * (s : ℝ) := by ring
    exact hdiv_le.trans (by simpa only [t', hexp_eq] using hb)

/-- Concrete `s = n ^ 3` Section 2 specialization: uniformly over all simple graphs `G` on `n`
    vertices (with `base G = (aux n).card + G.card`) and all thresholds `k ≤ n`, appending `F_{n^3}`
    preserves the exact vertex-cover decision at budget `n^3 + base G + k` while any bounded-fibre
    scalar encoding on `≤ δ * n^3` inputs fails at budget `n^3 + base G + k + c * n^3 / log (n^3)`
    on all but an exponentially small fraction of instances. -/
theorem theorem10_graph_yes_tail_n3 {c ρ ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (N₀ : ℕ), 0 < δ ∧ 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      let s := n ^ 3
      ∃ (d₀ : ℕ) (F : Finset (Finset (Table (Fin (d₀ + 1))))),
        F.Nonempty ∧
        (∀ T ∈ F, AllGatesSet T s ∧ ∀ f ∈ T, MonotoneTable f) ∧
        ∀ (G : Finset (Finset (Fin n))), Graph G → ∀ k : ℕ, k ≤ n →
          let mG := base G
          let F_app := F.image (appendFresh (targets (code n) (aux n) G))
          F_app.Nonempty ∧
          F_app.card = F.card ∧
          (∀ X ∈ F_app, Fits X (s + mG + k) ↔ ∃ C : Finset (Fin n), Cover G C ∧ C.card ≤ k) ∧
          ∀ (U : Type) [Fintype U]
            (enc : Finset (Table (CodeBit n ⊕ Option (Fin (d₀ + 1)))) → Table U) (L : ℝ),
            ((Fintype.card U + 1 : ℕ) : ℝ) ≤ δ * (s : ℝ) →
            (∀ g : Table U, ((F_app.filter fun X => enc X = g).card : ℝ) ≤ L) →
            L ≤ Real.exp (ρ * (s : ℝ) + δ * (s : ℝ)) →
            let t := Nat.floor ((s : ℝ) + (mG : ℝ) + (k : ℝ) + c * (s : ℝ) / Real.log (s : ℝ))
            ((F_app.filter fun X => Fits {enc X} t).card : ℝ) / (F_app.card : ℝ) ≤
              Real.exp (-(1 - Real.log 2 - c - ρ) * (s : ℝ) + ε * (s : ℝ)) := by
  obtain ⟨δ, S₀, hδ, hgen⟩ := theorem10_graph_yes_tail (c := c) (ρ := ρ) (ε := ε) hε
  obtain ⟨M, hM⟩ := exists_nat_gt (6168 / ε)
  let N₀ := max 2 (max S₀ ((M + 1) ^ 2))
  refine ⟨δ, N₀, hδ, le_max_left _ _, fun n hn => ?_⟩
  intro s
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnS₀ : S₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnM : (M + 1) ^ 2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hs_ge : S₀ ≤ s := hnS₀.trans (Nat.le_self_pow (by decide : 3 ≠ 0) n)
  obtain ⟨d₀, F, hne, hall, _, hgraph⟩ := hgen s hs_ge
  refine ⟨d₀, F, hne, hall, fun G hg k hk => ?_⟩
  have hG_card : G.card ≤ n ^ 2 := by
    have hsub : G ⊆ (univ : Finset (Fin n)).powersetCard 2 := by
      intro e he
      exact mem_powersetCard.mpr ⟨subset_univ _, hg e he⟩
    calc G.card ≤ ((univ : Finset (Fin n)).powersetCard 2).card := card_le_card hsub
      _ = Nat.choose n 2 := by simp
      _ ≤ n ^ 2 := by
        rw [Nat.choose_two_right]
        exact (Nat.div_le_self _ _).trans
          ((Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans (by rw [sq]))
  have haux_card : (aux n).card ≤ 512 * n := (aux_spec hn2).2
  have hmG_nat : base G + k ≤ 514 * n ^ 2 := by
    unfold base
    have hn_sq : n ≤ n ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) n
    nlinarith
  have hmG_le : ((base G + k : ℕ) : ℝ) ≤ (ε / 2) * (s : ℝ) / Real.log (s : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hs_cast : (s : ℝ) = (n : ℝ) ^ 3 := by simp [s]
    have hlog_s : Real.log (s : ℝ) = 3 * Real.log (n : ℝ) := by
      rw [hs_cast, Real.log_pow]; push_cast; rfl
    have hlog_s_pos : 0 < Real.log (s : ℝ) := by
      rw [hlog_s]
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      exact mul_pos (by norm_num) (Real.log_pos this)
    have hlog_n_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
      have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        conv_lhs => rw [← hsq, Real.log_pow]
        push_cast; rfl
      linarith
    have hsqrt_ge : 6168 / ε ≤ Real.sqrt (n : ℝ) := by
      have h1 : ((M + 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (M + 1 : ℕ))]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hnM)
      push_cast at h1
      linarith
    have h514 : (514 : ℝ) * (6 * Real.sqrt (n : ℝ)) ≤ (ε / 2) * (n : ℝ) := by
      have h1 : 6168 ≤ Real.sqrt (n : ℝ) * ε := (div_le_iff₀ hε).mp hsqrt_ge
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    rw [le_div_iff₀ hlog_s_pos]
    have hmG_r : ((base G + k : ℕ) : ℝ) ≤ 514 * (n : ℝ) ^ 2 := by exact_mod_cast hmG_nat
    calc ((base G + k : ℕ) : ℝ) * Real.log (s : ℝ)
        ≤ (514 * (n : ℝ) ^ 2) * (6 * Real.sqrt (n : ℝ)) := by
          apply mul_le_mul hmG_r (by linarith) hlog_s_pos.le (by positivity)
      _ = (n : ℝ) ^ 2 * (514 * (6 * Real.sqrt (n : ℝ))) := by ring
      _ ≤ (n : ℝ) ^ 2 * ((ε / 2) * (n : ℝ)) := mul_le_mul_of_nonneg_left h514 (by positivity)
      _ = (ε / 2) * (s : ℝ) := by rw [hs_cast]; ring
  exact hgraph (code_separates n) hg (aux_spec hn2).1 k hmG_le

/-- Lossless scalar encoding gap on joint yes graph instances (at `s = n ^ 3`):
    for any `c < 1 - log 2`, setting `γ = (1 - log 2 - c) / 2 > 0`, there exist `δ > 0` and
    `N₀ ≥ 2` such that for every `n ≥ N₀`, every yes graph `G` with a vertex cover of size `≤ k ≤ n`,
    there is a nonempty family `F_app` of appended instances such that every `X ∈ F_app` fits in
    joint budget `n^3 + base G + k`, yet for ANY injective scalar encoding `enc` on `≤ δ * n^3`
    inputs, at most an `exp (-γ * n^3)` fraction of `F_app` fits in scalar budget
    `⌊n^3 + base G + k + c * n^3 / log (n^3)⌋₊`. -/
theorem theorem10_graph_yes_lossless_gap {c : ℝ} (hc : c < 1 - Real.log 2) :
    let γ := (1 - Real.log 2 - c) / 2
    0 < γ ∧
    ∃ (δ : ℝ) (N₀ : ℕ), 0 < δ ∧ 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      let s := n ^ 3
      ∃ (d₀ : ℕ) (F : Finset (Finset (Table (Fin (d₀ + 1))))),
        F.Nonempty ∧
        (∀ T ∈ F, AllGatesSet T s ∧ ∀ f ∈ T, MonotoneTable f) ∧
        ∀ (G : Finset (Finset (Fin n))), Graph G → ∀ k : ℕ, k ≤ n →
          (∃ C : Finset (Fin n), Cover G C ∧ C.card ≤ k) →
          let mG := base G
          let F_app := F.image (appendFresh (targets (code n) (aux n) G))
          F_app.Nonempty ∧
          (∀ X ∈ F_app, Fits X (s + mG + k)) ∧
          ∀ (U : Type) [Fintype U]
            (enc : Finset (Table (CodeBit n ⊕ Option (Fin (d₀ + 1)))) → Table U),
            ((Fintype.card U + 1 : ℕ) : ℝ) ≤ δ * (s : ℝ) →
            Set.InjOn enc (F_app : Set (Finset (Table (CodeBit n ⊕ Option (Fin (d₀ + 1)))))) →
            let t := Nat.floor ((s : ℝ) + (mG : ℝ) + (k : ℝ) + c * (s : ℝ) / Real.log (s : ℝ))
            ((F_app.filter fun X => Fits {enc X} t).card : ℝ) / (F_app.card : ℝ) ≤
              Real.exp (-γ * (s : ℝ)) := by
  intro γ
  have hγ : 0 < γ := by simp only [γ]; linarith
  refine ⟨hγ, ?_⟩
  obtain ⟨δ, N₀, hδ, hN₀, htail⟩ := theorem10_graph_yes_tail_n3 (c := c) (ρ := 0) (ε := γ) hγ
  refine ⟨δ, N₀, hδ, hN₀, fun n hn => ?_⟩
  intro s
  obtain ⟨d₀, F, hne, hall, hG⟩ := htail n hn
  refine ⟨d₀, F, hne, hall, fun G hg k hk hyes => ?_⟩
  obtain ⟨hne_app, _, hiff, hbound⟩ := hG G hg k hk
  refine ⟨hne_app, fun X hX => (hiff X hX).mpr hyes, fun U _ enc hu hinj => ?_⟩
  intro t
  have hfib : ∀ g : Table U,
      (((F.image (appendFresh (targets (code n) (aux n) G))).filter fun X => enc X = g).card : ℝ) ≤ 1 := by
    intro g
    have h1 : ((F.image (appendFresh (targets (code n) (aux n) G))).filter fun X => enc X = g).card ≤ 1 := by
      rw [card_le_one]
      intro X₁ hX₁ X₂ hX₂
      exact hinj (mem_filter.mp hX₁).1 (mem_filter.mp hX₂).1
        (((mem_filter.mp hX₁).2).trans ((mem_filter.mp hX₂).2).symm)
    exact_mod_cast h1
  have h1_le : (1 : ℝ) ≤ Real.exp (0 * (s : ℝ) + δ * (s : ℝ)) :=
    Real.one_le_exp (by positivity)
  have hb := hbound U enc 1 hu hfib h1_le
  have hexp_eq : -(1 - Real.log 2 - c - 0) * (s : ℝ) + γ * (s : ℝ) = -γ * (s : ℝ) := by
    simp only [γ]; ring
  simpa only [hexp_eq, t, s] using hb

#check restrict_fresh_eliminates_constant_outputs
#check appended_graph_joint_cost
#check theorem10_graph_yes_tail
#check theorem10_graph_yes_tail_n3
#check theorem10_graph_yes_lossless_gap

#print axioms restrict_fresh_eliminates_constant_outputs
#print axioms appended_graph_joint_cost
#print axioms theorem10_graph_yes_tail
#print axioms theorem10_graph_yes_tail_n3
#print axioms theorem10_graph_yes_lossless_gap

end Multi.UnorderedGraphTest
end
