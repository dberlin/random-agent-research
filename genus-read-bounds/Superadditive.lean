import Mathlib
import GenusSanity

/-!
# The orientable genus is superadditive over disjoint induced subgraphs

This file proves `GenusReadBounds.genusSuperadditive : GenusSuperadditive`, the statement that
`Circuit.lean` records as "assumed outside fact 1", for the combinatorial (rotation-system)
definition of the orientable genus used in this project.  No topology is involved.

Outline.  For a rotation system `R` of a finite graph put `Q(R) = 2c + E - V - F`
(`RotationSystem.Q`, an integer), so that `R.genus = Q(R) / 2` once `Q(R) ≥ 0` is known.

* **Part A** (permutations).  `orbCount f` is the number of orbits of `f`.  Multiplying a
  permutation by a transposition changes the number of orbits by at most one
  (`orbCount_le_mul_swap`), and increases it when the two points lie in the same orbit
  (`orbCount_add_one_le_mul_swap`).  `bypass f x` removes `x` from its cycle.
* **Part B** (graphs).  Deleting an edge creates at most one new connected component, and none
  if the ends stay connected.
* **Part C** (edge deletion).  `RotationSystem.exists_deleteEdge`: deleting an edge `ab` (and
  skipping its two darts in the rotations at `a` and `b`) does not increase `Q`.  The face
  permutation of the new system, extended by two fixed points, is
  `bypass (bypass (φ * swap d₀ d₁) d₀) d₁`, where `φ` is the old face permutation and `d₀, d₁`
  are the two darts of `ab`.  If `d₀, d₁` lie in the same face, the face is cut in two
  (`F` grows by one, `c` by at most one); otherwise two faces merge and the rest of the face of
  `d₀` is a walk joining `b` to `a`, so `c` does not change.  A vertex that becomes isolated
  loses a fixed dart and gains the face that `RotationSystem.faces` gives to isolated
  vertices.  By induction on the number of edges: `Q ≥ 0` (`RotationSystem.Q_nonneg`) and
  `Q` does not increase when passing to a spanning subgraph (`RotationSystem.exists_of_le`).
* **Part D** (splitting).  If the vertices of `H` are covered by the disjoint ranges of two
  graph embeddings with no edge between the ranges, a rotation system of `H` restricts to both
  parts and `Q₁ + Q₂ ≤ Q` (`RotationSystem.exists_pullback_pair`).  Hence
  `genusOn G A + genusOn G B ≤ genusOn G (A ∪ B)` for disjoint finite `A, B`
  (`genusOn_add_le`), and `genusSuperadditive` follows by induction on the number of parts.
-/

namespace GenusReadBounds

open Equiv

/-! # Part A: counting orbits of permutations -/

section PartA

/-! ## Two abstract counting lemmas for quotients -/

/-- If passing from the quotient `X` to the quotient `Y` merges at most the two classes of
`x` and `y`, then `X` has at most one more element than `Y`. -/
theorem card_le_card_add_one_of_merge {α X Y : Type} [Finite Y] (ps : α → X) (pt : α → Y)
    (hs : Function.Surjective ps) (x y : α)
    (h : ∀ a b, pt a = pt b → ps a = ps b ∨
      ((ps a = ps x ∨ ps a = ps y) ∧ (ps b = ps x ∨ ps b = ps y))) :
    Nat.card X ≤ Nat.card Y + 1 := by
  classical
  let F : X → Option Y := fun q => if q = ps y then none else some (pt (Function.surjInv hs q))
  have hF : Function.Injective F := by
    intro q q' hqq
    by_cases h1 : q = ps y
    · by_cases h2 : q' = ps y
      · rw [h1, h2]
      · simp [F, h1, h2] at hqq
    · by_cases h2 : q' = ps y
      · simp [F, h1, h2] at hqq
      · simp only [F, h1, h2, ite_false, Option.some.injEq] at hqq
        have e1 := Function.surjInv_eq hs q
        have e2 := Function.surjInv_eq hs q'
        rcases h _ _ hqq with h3 | ⟨h3 | h3, h4 | h4⟩
        · rw [← e1, ← e2, h3]
        · rw [← e1, ← e2, h3, h4]
        · exact absurd (e2.symm.trans h4) h2
        · exact absurd (e1.symm.trans h3) h1
        · exact absurd (e1.symm.trans h3) h1
  have := Nat.card_le_card_of_injective F hF
  rwa [Finite.card_option] at this

/-- If the quotient `Y` refines the quotient `X` and separates two points that `X` identifies,
then `Y` has at least one more element than `X`. -/
theorem card_add_one_le_of_split {α X Y : Type} [Finite Y] (ps : α → X) (pt : α → Y)
    (hs : Function.Surjective ps) (x y : α)
    (h : ∀ a b, pt a = pt b → ps a = ps b) (hx : ps x = ps y) (hxy : pt x ≠ pt y) :
    Nat.card X + 1 ≤ Nat.card Y := by
  classical
  have hfin : Finite X := by
    have hinj : Function.Injective fun q : X => pt (Function.surjInv hs q) := by
      intro q q' hqq
      have := h _ _ hqq
      rwa [Function.surjInv_eq hs, Function.surjInv_eq hs] at this
    exact Finite.of_injective _ hinj
  let F : Option X → Y := fun o =>
    match o with
    | none => pt y
    | some q => if q = ps x then pt x else pt (Function.surjInv hs q)
  have hF : Function.Injective F := by
    intro o o' hoo
    have key : ∀ q : X, q ≠ ps x → ∀ z : α, ps z = ps x →
        pt z ≠ pt (Function.surjInv hs q) := by
      intro q hq z hz e
      have := h _ _ e
      rw [Function.surjInv_eq hs] at this
      exact hq (this.symm.trans hz)
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some q' =>
        exfalso
        by_cases h2 : q' = ps x
        · simp only [F, h2, ite_true] at hoo
          exact hxy hoo.symm
        · simp only [F, h2, ite_false] at hoo
          exact key q' h2 y hx.symm hoo
    | some q =>
      cases o' with
      | none =>
        exfalso
        by_cases h1 : q = ps x
        · simp only [F, h1, ite_true] at hoo
          exact hxy hoo
        · simp only [F, h1, ite_false] at hoo
          exact key q h1 y hx.symm hoo.symm
      | some q' =>
        by_cases h1 : q = ps x
        · by_cases h2 : q' = ps x
          · rw [h1, h2]
          · exfalso
            simp only [F, h1, h2, ite_true, ite_false] at hoo
            exact key q' h2 x rfl hoo
        · by_cases h2 : q' = ps x
          · exfalso
            simp only [F, h1, h2, ite_true, ite_false] at hoo
            exact key q h1 x rfl hoo.symm
          · simp only [F, h1, h2, ite_false] at hoo
            have := h _ _ hoo
            rw [Function.surjInv_eq hs, Function.surjInv_eq hs] at this
            rw [this]
  have := Nat.card_le_card_of_injective F hF
  rwa [Finite.card_option] at this

/-- If the quotient `Y` identifies only points identified by the quotient `X`, then `X` has at
most as many elements as `Y`. -/
theorem card_le_card_of_refine {α X Y : Type} [Finite Y] (ps : α → X) (pt : α → Y)
    (hs : Function.Surjective ps) (h : ∀ a b, pt a = pt b → ps a = ps b) :
    Nat.card X ≤ Nat.card Y := by
  have hinj : Function.Injective fun q : X => pt (Function.surjInv hs q) := by
    intro q q' hqq
    have := h _ _ hqq
    rwa [Function.surjInv_eq hs, Function.surjInv_eq hs] at this
  exact Nat.card_le_card_of_injective _ hinj

/-! ## Orbits of a permutation -/

/-- The number of orbits of a self-map, as the number of classes of the relation generated by
`a ∼ f a`.  (`RotationSystem.faces` is `orbCount` of the face map plus the isolated vertices.) -/
noncomputable def orbCount {α : Type} (f : α → α) : ℕ :=
  Nat.card (Quot fun a b : α => b = f a)

variable {α : Type}

theorem perm_apply_inv (f : Perm α) (x : α) : f (f⁻¹ x) = x := f.apply_symm_apply x

theorem perm_inv_apply (f : Perm α) (x : α) : f⁻¹ (f x) = x := f.symm_apply_apply x

theorem quot_mk_pow (f : Perm α) (n : ℕ) (x : α) :
    Quot.mk (fun a b : α => b = f a) ((f ^ n) x) = Quot.mk _ x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact (Quot.sound (r := fun a b : α => b = f a) rfl).symm.trans ih

theorem quot_eq_iff_sameCycle [Finite α] (f : Perm α) (x y : α) :
    Quot.mk (fun a b : α => b = f a) x = Quot.mk _ y ↔ f.SameCycle x y := by
  constructor
  · intro h
    have key : ∀ a b : α, Relation.EqvGen (fun a b : α => b = f a) a b → f.SameCycle a b := by
      intro a b h'
      induction h' with
      | rel a b hab =>
        subst hab
        exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl f a)
      | refl a => exact Perm.SameCycle.refl f a
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
    exact key x y (Quot.eqvGen_exact h)
  · intro h
    obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
    rw [← hi]
    exact (quot_mk_pow f i x).symm

theorem orbCount_congr {β : Type} (e : α ≃ β) (f : α → α) (g : β → β)
    (h : ∀ a, e (f a) = g (e a)) : orbCount f = orbCount g := by
  refine Nat.card_congr (Quot.congr e fun a b => ?_)
  constructor
  · intro hab
    rw [hab, h]
  · intro hab
    rw [← h] at hab
    exact e.injective hab

/-- Multiplying by a transposition loses at most one orbit. -/
theorem orbCount_le_mul_swap [Finite α] [DecidableEq α] (f : Perm α) (x y : α) :
    orbCount f ≤ orbCount (f * swap x y) + 1 := by
  refine card_le_card_add_one_of_merge (Quot.mk _) (Quot.mk _) Quot.mk_surjective x y ?_
  intro a b hab
  rw [quot_eq_iff_sameCycle] at hab
  simp only [quot_eq_iff_sameCycle]
  obtain ⟨n, -, hn⟩ := hab.exists_pow_eq'
  clear hab
  subst hn
  induction n with
  | zero => exact Or.inl (Perm.SameCycle.refl f a)
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    set c := ((f * swap x y) ^ n) a with hc
    rw [Perm.mul_apply]
    by_cases hcx : c = x
    · rw [hcx, swap_apply_left]
      rw [hcx] at ih
      refine Or.inr ⟨?_, Or.inr (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl f y))⟩
      rcases ih with ih | ih
      · exact Or.inl ih
      · exact ih.1
    · by_cases hcy : c = y
      · rw [hcy, swap_apply_right]
        rw [hcy] at ih
        refine Or.inr ⟨?_, Or.inl (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl f x))⟩
        rcases ih with ih | ih
        · exact Or.inr ih
        · exact ih.1
      · rw [swap_apply_of_ne_of_ne hcx hcy]
        rcases ih with ih | ih
        · exact Or.inl (Perm.sameCycle_apply_right.mpr ih)
        · refine Or.inr ⟨ih.1, ?_⟩
          rcases ih.2 with h2 | h2
          · exact Or.inl (Perm.sameCycle_apply_left.mpr h2)
          · exact Or.inr (Perm.sameCycle_apply_left.mpr h2)

/-- Orbits of `f * swap x y` are contained in orbits of `f` when `x` and `y` are in the same
orbit of `f`. -/
theorem sameCycle_of_sameCycle_mul_swap [Finite α] [DecidableEq α] (f : Perm α) {x y : α}
    (hxy : f.SameCycle x y) {a b : α} (hab : (f * swap x y).SameCycle a b) :
    f.SameCycle a b := by
  obtain ⟨n, -, hn⟩ := hab.exists_pow_eq'
  clear hab
  subst hn
  induction n with
  | zero => exact Perm.SameCycle.refl f a
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    set c := ((f * swap x y) ^ n) a with hc
    rw [Perm.mul_apply]
    by_cases hcx : c = x
    · rw [hcx, swap_apply_left]
      rw [hcx] at ih
      exact Perm.sameCycle_apply_right.mpr (ih.trans hxy)
    · by_cases hcy : c = y
      · rw [hcy, swap_apply_right]
        rw [hcy] at ih
        exact Perm.sameCycle_apply_right.mpr (ih.trans hxy.symm)
      · rw [swap_apply_of_ne_of_ne hcx hcy]
        exact Perm.sameCycle_apply_right.mpr ih

/-- Cutting a cycle: if `x ≠ y` are in the same orbit of `f`, they are in different orbits of
`f * swap x y`. -/
theorem not_sameCycle_mul_swap [Finite α] [DecidableEq α] (f : Perm α) {x y : α}
    (hxy : f.SameCycle x y) (hne : x ≠ y) : ¬ (f * swap x y).SameCycle x y := by
  intro hg
  -- the minimal period `n` of `x`
  have hex : ∃ n, 0 < n ∧ (f ^ n) x = x :=
    ⟨orderOf f, orderOf_pos f, by rw [pow_orderOf_eq_one]; rfl⟩
  classical
  set n := Nat.find hex with hn
  have hn0 : 0 < n := (Nat.find_spec hex).1
  have hnx : (f ^ n) x = x := (Nat.find_spec hex).2
  have hmin : ∀ j, 0 < j → j < n → (f ^ j) x ≠ x := fun j hj0 hjn hjx =>
    Nat.find_min hex hjn ⟨hj0, hjx⟩
  -- `y = f ^ m x` with `0 < m < n`
  obtain ⟨i, -, hi⟩ := hxy.exists_pow_eq'
  have hmul : ∀ q : ℕ, (f ^ (n * q)) x = x := fun q => by
    rw [pow_mul]
    exact Perm.pow_apply_eq_self_of_apply_eq_self hnx q
  have hm : (f ^ (i % n)) x = y := by
    have h1 : i = i % n + n * (i / n) := (Nat.mod_add_div i n).symm
    have h2 : (f ^ i) x = (f ^ (i % n)) ((f ^ (n * (i / n))) x) := by
      conv_lhs => rw [h1, pow_add, Perm.mul_apply]
    rw [hmul] at h2
    rw [← h2, hi]
  set m := i % n with hmdef
  have hmn : m < n := Nat.mod_lt i hn0
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exfalso
      rw [h0] at hm
      exact hne hm
    · exact h0
  have hdiff : ∀ j, m < j → j ≤ n → (f ^ j) x ≠ (f ^ m) x := by
    intro j hmj hjn hj
    have h1 : j = m + (j - m) := by omega
    rw [h1, pow_add, Perm.mul_apply] at hj
    exact hmin (j - m) (by omega) (by omega) ((f ^ m).injective hj)
  -- the invariant set
  have hinv : ∀ k : ℕ, ∃ j, m < j ∧ j ≤ n ∧ (f ^ j) x = ((f * swap x y) ^ k) x := by
    intro k
    induction k with
    | zero => exact ⟨n, hmn, le_rfl, hnx⟩
    | succ k ih =>
      obtain ⟨j, hmj, hjn, hj⟩ := ih
      rw [pow_succ', Perm.mul_apply, ← hj, Perm.mul_apply]
      rcases Nat.lt_or_ge j n with hlt | hge
      · have hjx : (f ^ j) x ≠ x := hmin j (by omega) hlt
        have hjy : (f ^ j) x ≠ y := by
          rw [← hm]
          exact hdiff j hmj hjn
        refine ⟨j + 1, by omega, by omega, ?_⟩
        rw [swap_apply_of_ne_of_ne hjx hjy, pow_succ', Perm.mul_apply]
      · have hjn' : j = n := le_antisymm hjn hge
        refine ⟨m + 1, by omega, by omega, ?_⟩
        rw [hjn', hnx, swap_apply_left, pow_succ', Perm.mul_apply, hm]
  obtain ⟨k, -, hk⟩ := hg.exists_pow_eq'
  obtain ⟨j, hmj, hjn, hj⟩ := hinv k
  rw [hk, ← hm] at hj
  exact hdiff j hmj hjn hj

/-- Multiplying by a transposition of two distinct points of the same orbit gains an orbit. -/
theorem orbCount_add_one_le_mul_swap [Finite α] [DecidableEq α] (f : Perm α) {x y : α}
    (hxy : f.SameCycle x y) (hne : x ≠ y) :
    orbCount f + 1 ≤ orbCount (f * swap x y) := by
  refine card_add_one_le_of_split (Quot.mk _) (Quot.mk _) Quot.mk_surjective x y ?_ ?_ ?_
  · intro a b hab
    rw [quot_eq_iff_sameCycle] at hab ⊢
    exact sameCycle_of_sameCycle_mul_swap f hxy hab
  · rw [quot_eq_iff_sameCycle]
    exact hxy
  · rw [Ne, quot_eq_iff_sameCycle]
    exact not_sameCycle_mul_swap f hxy hne

/-- Removing a non-fixed point `x` from its cycle (and making it a fixed point) gains an
orbit. -/
theorem orbCount_add_one_le_bypass [Finite α] [DecidableEq α] (f : Perm α) {x : α}
    (hx : f x ≠ x) : orbCount f + 1 ≤ orbCount (f * swap x (f⁻¹ x)) := by
  apply orbCount_add_one_le_mul_swap
  · exact Perm.sameCycle_symm_apply_right.mpr (Perm.SameCycle.refl f x)
  · intro h
    apply hx
    conv_lhs => rw [h]
    exact perm_apply_inv f x

/-- Removing `x` from its cycle keeps all other points of each cycle together. -/
theorem sameCycle_bypass [Finite α] [DecidableEq α] (f : Perm α) (x : α) {a b : α}
    (ha : a ≠ x) (hb : b ≠ x) (hab : f.SameCycle a b) :
    (f * swap x (f⁻¹ x)).SameCycle a b := by
  obtain ⟨n, -, hn⟩ := hab.exists_pow_eq'
  clear hab
  subst hn
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    match n, ih, hb with
    | 0, _, _ => exact Perm.SameCycle.refl _ a
    | n + 1, ih, hb =>
      rw [pow_succ, Perm.mul_apply] at hb ⊢
      have hstep : (f * swap x (f⁻¹ x)).SameCycle a ((f * swap x (f⁻¹ x)) a) :=
        Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ a)
      by_cases hfa : f a = x
      · -- `a = f⁻¹ x`, and the new permutation jumps over `x`
        have ha' : a = f⁻¹ x := by
          rw [← hfa]
          exact (perm_inv_apply f a).symm
        have hfx : f x ≠ x := by
          intro h
          exact ha (f.injective (hfa.trans h.symm))
        have hval : (f * swap x (f⁻¹ x)) a = f x := by
          rw [Perm.mul_apply, ha', swap_apply_right]
        match n, ih, hb with
        | 0, _, hb =>
          exfalso
          apply hb
          rw [pow_zero, Perm.one_apply, hfa]
        | n + 1, ih, hb =>
          rw [pow_succ, Perm.mul_apply, hfa] at hb ⊢
          rw [hval] at hstep
          exact hstep.trans (ih n (by omega) hfx hb)
      · have ha2 : a ≠ f⁻¹ x := by
          intro h
          apply hfa
          rw [h]
          exact perm_apply_inv f x
        have hval : (f * swap x (f⁻¹ x)) a = f a := by
          rw [Perm.mul_apply, swap_apply_of_ne_of_ne ha ha2]
        rw [hval] at hstep
        exact hstep.trans (ih n (by omega) hfa hb)

/-- Orbits of a permutation versus orbits of its restriction to an invariant subtype. -/
theorem orbCount_le_subtypePerm [Finite α] (f : Perm α) {p : α → Prop}
    (hp : ∀ x, p (f x) ↔ p x) :
    orbCount f ≤ orbCount (f.subtypePerm hp) + Nat.card {x : α // ¬ p x} := by
  classical
  let F : Quot (fun a b : {x : α // p x} => b = f.subtypePerm hp a) ⊕ {x : α // ¬ p x} →
      Quot (fun a b : α => b = f a) :=
    Sum.elim (Quot.map Subtype.val (fun a b hab => by rw [hab]; rfl)) (fun z => Quot.mk _ z.1)
  have hF : Function.Surjective F := by
    intro q
    induction q using Quot.ind with
    | mk a =>
      by_cases ha : p a
      · exact ⟨Sum.inl (Quot.mk _ ⟨a, ha⟩), rfl⟩
      · exact ⟨Sum.inr ⟨a, ha⟩, rfl⟩
  have := Nat.card_le_card_of_surjective F hF
  rwa [Nat.card_sum] at this

/-! ## Removing a point from its cycle -/

/-- `bypass f x`: remove `x` from its cycle of `f` and make it a fixed point. -/
def bypass [DecidableEq α] (f : Perm α) (x : α) : Perm α := f * swap x (f⁻¹ x)

theorem bypass_self [DecidableEq α] (f : Perm α) (x : α) : bypass f x x = x := by
  unfold bypass
  rw [Perm.mul_apply, swap_apply_left]
  exact perm_apply_inv f x

theorem bypass_apply_of_ne [DecidableEq α] (f : Perm α) {x z : α} (hz : z ≠ x)
    (hfz : f z ≠ x) : bypass f x z = f z := by
  unfold bypass
  have hz2 : z ≠ f⁻¹ x := by
    intro h
    apply hfz
    rw [h]
    exact perm_apply_inv f x
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne hz hz2]

theorem bypass_of_fixed [DecidableEq α] (f : Perm α) {x : α} (hx : f x = x) :
    bypass f x = f := by
  unfold bypass
  have h : f⁻¹ x = x := by
    conv_lhs => rw [← hx]
    exact perm_inv_apply f x
  rw [h, swap_self]
  rfl

/-- A function that is invariant under `f` is invariant under `bypass f x`. -/
theorem bypass_invariant [DecidableEq α] {β : Type} (f : Perm α) (x : α) (g : α → β)
    (hg : ∀ z, g (f z) = g z) (z : α) : g (bypass f x z) = g z := by
  unfold bypass
  rw [Perm.mul_apply, hg]
  by_cases hz : z = x
  · rw [hz, swap_apply_left]
    have := hg (f⁻¹ x)
    rw [perm_apply_inv] at this
    exact this.symm
  · by_cases hz2 : z = f⁻¹ x
    · rw [hz2, swap_apply_right]
      have := hg (f⁻¹ x)
      rw [perm_apply_inv] at this
      exact this
    · rw [swap_apply_of_ne_of_ne hz hz2]

/-- `bypass` commutes with right multiplication by a permutation fixing the point. -/
theorem bypass_mul_of_fixed [DecidableEq α] (f τ : Perm α) {x : α} (hτ : τ x = x) :
    bypass f x * τ = bypass (f * τ) x := by
  unfold bypass
  have h1 : τ⁻¹ x = x := by
    conv_lhs => rw [← hτ]
    exact perm_inv_apply τ x
  have h2 : swap x ((f * τ)⁻¹ x) = τ⁻¹ * swap x (f⁻¹ x) * τ⁻¹⁻¹ := by
    rw [← swap_apply_apply, h1, mul_inv_rev, Perm.mul_apply]
  rw [h2]
  group

theorem orbCount_bypass_ge [Finite α] [DecidableEq α] (f : Perm α) (x : α) :
    orbCount f + (if f x = x then 0 else 1) ≤ orbCount (bypass f x) := by
  by_cases hx : f x = x
  · rw [bypass_of_fixed f hx, ite_eq_left hx]
    exact le_rfl
  · rw [ite_eq_right hx]
    exact orbCount_add_one_le_bypass f hx

theorem sameCycle_bypass' [Finite α] [DecidableEq α] (f : Perm α) (x : α) {a b : α}
    (ha : a ≠ x) (hb : b ≠ x) (hab : f.SameCycle a b) : (bypass f x).SameCycle a b :=
  sameCycle_bypass f x ha hb hab

end PartA

/-! # Part B: connected components and edges under deletion of one edge -/

section PartB

variable {V : Type}

/-- Reachability in `G` versus reachability after deleting the edge `ab`. -/
theorem reachable_deleteEdge_or (G : SimpleGraph V) (a b : V) {u v : V}
    (h : G.Reachable u v) :
    (G.deleteEdges {s(a, b)}).Reachable u v ∨
      (((G.deleteEdges {s(a, b)}).Reachable u a ∨ (G.deleteEdges {s(a, b)}).Reachable u b) ∧
        ((G.deleteEdges {s(a, b)}).Reachable v a ∨ (G.deleteEdges {s(a, b)}).Reachable v b)) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons u w v hadj p ih =>
    by_cases he : s(u, w) = s(a, b)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with ih | ih
        · exact Or.inr ⟨Or.inl (SimpleGraph.Reachable.refl _), Or.inr ih.symm⟩
        · exact Or.inr ⟨Or.inl (SimpleGraph.Reachable.refl _), ih.2⟩
      · rcases ih with ih | ih
        · exact Or.inr ⟨Or.inr (SimpleGraph.Reachable.refl _), Or.inl ih.symm⟩
        · exact Or.inr ⟨Or.inr (SimpleGraph.Reachable.refl _), ih.2⟩
    · have hadj' : (G.deleteEdges {s(a, b)}).Adj u w := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hadj, he⟩
      rcases ih with ih | ih
      · exact Or.inl (hadj'.reachable.trans ih)
      · refine Or.inr ⟨?_, ih.2⟩
        rcases ih.1 with h1 | h1
        · exact Or.inl (hadj'.reachable.trans h1)
        · exact Or.inr (hadj'.reachable.trans h1)

/-- Deleting one edge creates at most one new connected component. -/
theorem card_connectedComponent_deleteEdge_le [Finite V] (G : SimpleGraph V) (a b : V) :
    Nat.card (G.deleteEdges {s(a, b)}).ConnectedComponent
      ≤ Nat.card G.ConnectedComponent + 1 := by
  refine card_le_card_add_one_of_merge (G.deleteEdges {s(a, b)}).connectedComponentMk
    G.connectedComponentMk Quot.mk_surjective a b ?_
  intro u v huv
  have h := reachable_deleteEdge_or G a b (SimpleGraph.ConnectedComponent.exact huv)
  simp only [SimpleGraph.ConnectedComponent.eq]
  exact h

/-- Deleting an edge whose ends stay connected creates no new connected component. -/
theorem card_connectedComponent_deleteEdge_le_of_reachable [Finite V] (G : SimpleGraph V)
    (a b : V) (hab : (G.deleteEdges {s(a, b)}).Reachable a b) :
    Nat.card (G.deleteEdges {s(a, b)}).ConnectedComponent ≤ Nat.card G.ConnectedComponent := by
  refine card_le_card_of_refine (G.deleteEdges {s(a, b)}).connectedComponentMk
    G.connectedComponentMk Quot.mk_surjective ?_
  intro u v huv
  have h := reachable_deleteEdge_or G a b (SimpleGraph.ConnectedComponent.exact huv)
  rw [SimpleGraph.ConnectedComponent.eq]
  rcases h with h | ⟨h1 | h1, h2 | h2⟩
  · exact h
  · exact h1.trans h2.symm
  · exact h1.trans (hab.trans h2.symm)
  · exact h1.trans (hab.symm.trans h2.symm)
  · exact h1.trans h2.symm

/-- Deleting an edge removes exactly one edge. -/
theorem card_edgeSet_deleteEdge [Finite V] (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) :
    Nat.card (G.deleteEdges {s(a, b)}).edgeSet + 1 = Nat.card G.edgeSet := by
  rw [SimpleGraph.edgeSet_deleteEdges, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_sdiff_singleton_add_one (show s(a, b) ∈ G.edgeSet from hab)

/-- Counting newly isolated vertices. -/
theorem ncard_add_ite_le [Finite V] (S S' : Set V) (a b : V) (hS : S ⊆ S') (haS : a ∉ S)
    (hbS : b ∉ S) (hab : a ≠ b) (c0 c1 : Prop) [Decidable c0] [Decidable c1]
    (h0 : c0 → a ∈ S') (h1 : c1 → b ∈ S') :
    S.ncard + (if c0 then 1 else 0) + (if c1 then 1 else 0) ≤ S'.ncard := by
  by_cases hc0 : c0
  · by_cases hc1 : c1
    · rw [ite_eq_left hc0, ite_eq_left hc1]
      have hsub : insert b (insert a S) ⊆ S' :=
        Set.insert_subset (h1 hc1) (Set.insert_subset (h0 hc0) hS)
      have hb' : b ∉ insert a S := by
        rw [Set.mem_insert_iff]
        rintro (h | h)
        · exact hab h.symm
        · exact hbS h
      have := Set.ncard_le_ncard hsub
      rw [Set.ncard_insert_of_notMem hb', Set.ncard_insert_of_notMem haS] at this
      exact this
    · rw [ite_eq_left hc0, ite_eq_right hc1]
      have hsub : insert a S ⊆ S' := Set.insert_subset (h0 hc0) hS
      have := Set.ncard_le_ncard hsub
      rw [Set.ncard_insert_of_notMem haS] at this
      exact this
  · by_cases hc1 : c1
    · rw [ite_eq_right hc0, ite_eq_left hc1]
      have hsub : insert b S ⊆ S' := Set.insert_subset (h1 hc1) hS
      have := Set.ncard_le_ncard hsub
      rw [Set.ncard_insert_of_notMem hbS] at this
      exact this
    · rw [ite_eq_right hc0, ite_eq_right hc1]
      exact Set.ncard_le_ncard hS

end PartB

/-! # Part C: deleting an edge from a rotation system -/

section PartC

variable {V : Type} {G : SimpleGraph V}

/-- The integer Euler defect `2c + E - V - F` of a rotation system (twice its genus). -/
noncomputable def RotationSystem.Q (R : RotationSystem G) : ℤ :=
  2 * (Nat.card G.ConnectedComponent : ℤ) + (Nat.card G.edgeSet : ℤ) - (Nat.card V : ℤ)
    - (R.faces : ℤ)

theorem RotationSystem.faces_eq (R : RotationSystem G) :
    R.faces = orbCount (fun d : G.Dart => R.σ d.symm)
      + Nat.card {v : V // ∀ u, ¬ G.Adj v u} := rfl

theorem finite_dart [Finite V] (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective (SimpleGraph.Dart.toProd : G.Dart → V × V)
    SimpleGraph.Dart.toProd_injective

/-- The darts of `G` minus the edge `ab` are the darts of `G` other than the two darts of
`ab`. -/
theorem exists_dartEquiv_deleteEdge (G : SimpleGraph V) {a b : V} (d0 d1 : G.Dart)
    (h0 : d0.toProd = (a, b)) (h1 : d1.toProd = (b, a)) :
    ∃ e : (G.deleteEdges {s(a, b)}).Dart ≃ {d : G.Dart // d ≠ d0 ∧ d ≠ d1},
      ∀ d, (e d : G.Dart).toProd = d.toProd := by
  have hadj : ∀ d : (G.deleteEdges {s(a, b)}).Dart,
      G.Adj d.fst d.snd ∧ s(d.fst, d.snd) ≠ s(a, b) := by
    intro d
    have := (SimpleGraph.deleteEdges_adj).mp d.adj
    exact ⟨this.1, fun h => this.2 (Set.mem_singleton_iff.mpr h)⟩
  let F : (G.deleteEdges {s(a, b)}).Dart → {d : G.Dart // d ≠ d0 ∧ d ≠ d1} := fun d =>
    ⟨⟨d.toProd, (hadj d).1⟩, by
      constructor
      · intro h
        apply (hadj d).2
        have h' : d.toProd = (a, b) := (congrArg SimpleGraph.Dart.toProd h).trans h0
        have e1 : d.fst = a := congrArg Prod.fst h'
        have e2 : d.snd = b := congrArg Prod.snd h'
        rw [e1, e2]
      · intro h
        apply (hadj d).2
        have h' : d.toProd = (b, a) := (congrArg SimpleGraph.Dart.toProd h).trans h1
        have e1 : d.fst = b := congrArg Prod.fst h'
        have e2 : d.snd = a := congrArg Prod.snd h'
        rw [e1, e2]
        exact Sym2.eq_swap⟩
  have hF : Function.Bijective F := by
    constructor
    · intro d d' h
      have := congrArg (fun x : {d : G.Dart // d ≠ d0 ∧ d ≠ d1} => x.1.toProd) h
      exact SimpleGraph.Dart.ext _ _ this
    · rintro ⟨d, hd0, hd1⟩
      have hd : (G.deleteEdges {s(a, b)}).Adj d.fst d.snd := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨d.adj, ?_⟩
        intro hmem
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact hd0 (SimpleGraph.Dart.ext _ _ ((Prod.ext e1 e2).trans h0.symm))
        · exact hd1 (SimpleGraph.Dart.ext _ _ ((Prod.ext e1 e2).trans h1.symm))
      exact ⟨⟨d.toProd, hd⟩, Subtype.ext (SimpleGraph.Dart.ext _ _ rfl)⟩
  exact ⟨Equiv.ofBijective F hF, fun d => rfl⟩

/-- Transport of a tail-preserving permutation of a set `p` of darts of `G` to a rotation
system of a graph `G'` whose darts are identified with `p`. -/
theorem exists_rotationSystem_of_dartEquiv {V V' : Type} [Finite V] {G : SimpleGraph V}
    {G' : SimpleGraph V'} (f : V' → V) (hf : Function.Injective f) (p : G.Dart → Prop)
    (e : G'.Dart ≃ {d : G.Dart // p d}) (he : ∀ d, (e d : G.Dart).fst = f d.fst)
    (τ : Perm G.Dart) (hp : ∀ d, p (τ d) ↔ p d) (hfst : ∀ d, (τ d).fst = d.fst)
    (htr : ∀ d d', p d → p d' → d.fst = d'.fst → τ.SameCycle d d') :
    ∃ R' : RotationSystem G', ∀ d, (e (R'.σ d) : G.Dart) = τ (e d) := by
  have : Finite G.Dart := finite_dart G
  let σ' : Perm G'.Dart := e.trans ((τ.subtypePerm hp).trans e.symm)
  have hkey : ∀ d, (e (σ' d) : G.Dart) = τ (e d) := by
    intro d
    show ((e (e.symm (τ.subtypePerm hp (e d))) : {d : G.Dart // p d}) : G.Dart) = τ (e d)
    rw [Equiv.apply_symm_apply]
    rfl
  have hpow : ∀ (k : ℕ) d, (e ((σ' ^ k) d) : G.Dart) = (τ ^ k) (e d) := by
    intro k
    induction k with
    | zero =>
      intro d
      rfl
    | succ k ih =>
      intro d
      rw [pow_succ', Perm.mul_apply, hkey, ih, pow_succ', Perm.mul_apply]
  refine ⟨⟨σ', ?_, ?_⟩, hkey⟩
  · intro d
    apply hf
    rw [← he, ← he, hkey, hfst]
  · intro d d' hdd
    have h1 : (e d : G.Dart).fst = (e d' : G.Dart).fst := by rw [he, he, hdd]
    obtain ⟨k, -, hk⟩ := (htr _ _ (e d).2 (e d').2 h1).exists_pow_eq'
    refine ⟨k, ?_⟩
    apply e.injective
    apply Subtype.ext
    rw [hpow]
    exact hk

/-- **Edge deletion.**  Deleting an edge from a graph with a rotation system gives a rotation
system of the smaller graph whose Euler defect is not larger. -/
theorem RotationSystem.exists_deleteEdge [Finite V] (R : RotationSystem G) {a b : V}
    (hab : G.Adj a b) :
    ∃ R' : RotationSystem (G.deleteEdges {s(a, b)}), R'.Q ≤ R.Q := by
  classical
  have : Finite G.Dart := finite_dart G
  have hne : a ≠ b := hab.ne
  obtain ⟨d0, h0⟩ : ∃ d0 : G.Dart, d0.toProd = (a, b) := ⟨⟨(a, b), hab⟩, rfl⟩
  obtain ⟨d1, h1⟩ : ∃ d1 : G.Dart, d1.toProd = (b, a) := ⟨⟨(b, a), hab.symm⟩, rfl⟩
  have h0f : d0.fst = a := congrArg Prod.fst h0
  have h0s : d0.snd = b := congrArg Prod.snd h0
  have h1f : d1.fst = b := congrArg Prod.fst h1
  have h1s : d1.snd = a := congrArg Prod.snd h1
  have hd01 : d0 ≠ d1 := fun h =>
    hne (h0f.symm.trans ((congrArg (fun d : G.Dart => d.fst) h).trans h1f))
  have hsymm0 : d0.symm = d1 :=
    SimpleGraph.Dart.ext _ _ ((congrArg Prod.swap h0).trans h1.symm)
  have hsymm1 : d1.symm = d0 :=
    SimpleGraph.Dart.ext _ _ ((congrArg Prod.swap h1).trans h0.symm)
  obtain ⟨e, he⟩ := exists_dartEquiv_deleteEdge G d0 d1 h0 h1
  -- the dart reversal, and the dart reversal of the smaller graph extended by fixed points
  obtain ⟨α, hα⟩ : ∃ α : Perm G.Dart, ∀ d, α d = d.symm :=
    ⟨SimpleGraph.Dart.symm_involutive.toPerm _, fun _ => rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β : Perm G.Dart, β = α * swap d0 d1 := ⟨_, rfl⟩
  have hβ0 : β d0 = d0 := by
    rw [hβdef, Perm.mul_apply, swap_apply_left, hα, hsymm1]
  have hβ1 : β d1 = d1 := by
    rw [hβdef, Perm.mul_apply, swap_apply_right, hα, hsymm0]
  have hβ : ∀ d, d ≠ d0 → d ≠ d1 → β d = d.symm := by
    intro d hd0 hd1
    rw [hβdef, Perm.mul_apply, swap_apply_of_ne_of_ne hd0 hd1, hα]
  -- the new rotation
  obtain ⟨σ0, hσ0def⟩ : ∃ σ0 : Perm G.Dart, σ0 = bypass R.σ d0 := ⟨_, rfl⟩
  obtain ⟨σt, hσtdef⟩ : ∃ σt : Perm G.Dart, σt = bypass σ0 d1 := ⟨_, rfl⟩
  have hσ0fst : ∀ d, (σ0 d).fst = d.fst := by
    rw [hσ0def]
    exact bypass_invariant R.σ d0 (fun d => d.fst) R.fst_σ
  have hσtfst : ∀ d, (σt d).fst = d.fst := by
    rw [hσtdef]
    exact bypass_invariant σ0 d1 (fun d => d.fst) hσ0fst
  have hσt1 : σt d1 = d1 := by
    rw [hσtdef]
    exact bypass_self σ0 d1
  have hσ00 : σ0 d0 = d0 := by
    rw [hσ0def]
    exact bypass_self R.σ d0
  have hσt0 : σt d0 = d0 := by
    rw [hσtdef, bypass_apply_of_ne σ0 hd01 (by rw [hσ00]; exact hd01)]
    exact hσ00
  have hfix : ∀ γ : Perm G.Dart, γ d0 = d0 → γ d1 = d1 →
      ∀ d, (γ d ≠ d0 ∧ γ d ≠ d1) ↔ (d ≠ d0 ∧ d ≠ d1) := by
    intro γ hγ0 hγ1 d
    constructor
    · rintro ⟨g0, g1⟩
      refine ⟨fun h => g0 ?_, fun h => g1 ?_⟩
      · rw [h]
        exact hγ0
      · rw [h]
        exact hγ1
    · rintro ⟨g0, g1⟩
      exact ⟨fun h => g0 (γ.injective (h.trans hγ0.symm)),
        fun h => g1 (γ.injective (h.trans hγ1.symm))⟩
  have hp : ∀ d, (σt d ≠ d0 ∧ σt d ≠ d1) ↔ (d ≠ d0 ∧ d ≠ d1) := hfix σt hσt0 hσt1
  have htr : ∀ d d', (d ≠ d0 ∧ d ≠ d1) → (d' ≠ d0 ∧ d' ≠ d1) → d.fst = d'.fst →
      σt.SameCycle d d' := by
    intro d d' hd hd' hfst
    obtain ⟨k, hk⟩ := R.transitive d d' hfst
    have hsc : R.σ.SameCycle d d' := ⟨(k : ℤ), by rw [zpow_natCast]; exact hk⟩
    rw [hσtdef, hσ0def]
    exact sameCycle_bypass' _ d1 hd.2 hd'.2 (sameCycle_bypass' R.σ d0 hd.1 hd'.1 hsc)
  obtain ⟨R', hR'⟩ := exists_rotationSystem_of_dartEquiv (G := G)
    (G' := G.deleteEdges {s(a, b)}) id Function.injective_id _ e
    (fun d => congrArg Prod.fst (he d)) σt hp hσtfst htr
  refine ⟨R', ?_⟩
  -- the face permutations
  obtain ⟨φ, hφdef⟩ : ∃ φ : Perm G.Dart, φ = R.σ * α := ⟨_, rfl⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : Perm G.Dart, ψ = R.σ * β := ⟨_, rfl⟩
  have hφ : ∀ d, φ d = R.σ d.symm := by
    intro d
    rw [hφdef, Perm.mul_apply, hα]
  have hψφ : ψ = φ * swap d0 d1 := by
    rw [hψdef, hφdef, hβdef, mul_assoc]
  obtain ⟨ψ1, hψ1def⟩ : ∃ ψ1 : Perm G.Dart, ψ1 = bypass ψ d0 := ⟨_, rfl⟩
  have hφt : σt * β = bypass ψ1 d1 := by
    rw [hσtdef, hσ0def, hψ1def, hψdef, bypass_mul_of_fixed _ β hβ1,
      bypass_mul_of_fixed _ β hβ0]
  have hψ0 : ψ d0 = R.σ d0 := by
    rw [hψdef, Perm.mul_apply, hβ0]
  have hψ1 : ψ d1 = R.σ d1 := by
    rw [hψdef, Perm.mul_apply, hβ1]
  have hσd1 : R.σ d1 ≠ d0 := fun h =>
    hne ((h0f.symm.trans ((congrArg (fun d : G.Dart => d.fst) h).symm.trans
      (R.fst_σ d1))).trans h1f)
  have hψ1d1 : ψ1 d1 = R.σ d1 := by
    rw [hψ1def, bypass_apply_of_ne ψ hd01.symm (by rw [hψ1]; exact hσd1)]
    exact hψ1
  -- orbit counts
  have hc1 := orbCount_bypass_ge ψ d0
  rw [← hψ1def, hψ0] at hc1
  have hc2 := orbCount_bypass_ge ψ1 d1
  rw [← hφt, hψ1d1] at hc2
  have hp2 : ∀ d, ((σt * β) d ≠ d0 ∧ (σt * β) d ≠ d1) ↔ (d ≠ d0 ∧ d ≠ d1) :=
    hfix (σt * β) (by rw [Perm.mul_apply, hβ0, hσt0]) (by rw [Perm.mul_apply, hβ1, hσt1])
  have hc3 := orbCount_le_subtypePerm (σt * β) (p := fun d => d ≠ d0 ∧ d ≠ d1) hp2
  have hc4 : orbCount (fun d : (G.deleteEdges {s(a, b)}).Dart => R'.σ d.symm)
      = orbCount ((σt * β).subtypePerm (p := fun d => d ≠ d0 ∧ d ≠ d1) hp2) := by
    refine orbCount_congr e _ _ (fun d => Subtype.ext ?_)
    rw [hR']
    show σt (e d.symm : G.Dart) = σt (β (e d : G.Dart))
    rw [hβ _ (e d).2.1 (e d).2.2]
    congr 1
    apply SimpleGraph.Dart.ext
    rw [he]
    show d.toProd.swap = (e d : G.Dart).toProd.swap
    rw [he]
  have hc5 : Nat.card {d : G.Dart // ¬ (d ≠ d0 ∧ d ≠ d1)} ≤ 2 := by
    have hsub : {d : G.Dart | ¬ (d ≠ d0 ∧ d ≠ d1)} ⊆ ({d0, d1} : Set G.Dart) := by
      intro d hd
      by_cases hd0 : d = d0
      · exact Or.inl hd0
      · right
        by_contra hd1
        exact hd ⟨hd0, hd1⟩
    have := Set.ncard_le_ncard hsub
    rw [Set.ncard_pair hd01] at this
    exact this
  -- isolated vertices
  have hiso := ncard_add_ite_le {v : V | ∀ u, ¬ G.Adj v u}
    {v : V | ∀ u, ¬ (G.deleteEdges {s(a, b)}).Adj v u} a b
    (fun v hv u hu => hv u ((SimpleGraph.deleteEdges_adj).mp hu).1)
    (fun h => h b hab) (fun h => h a hab.symm) hne (R.σ d0 = d0) (R.σ d1 = d1)
    (by
      intro h u hu
      obtain ⟨hu1, hu2⟩ := (SimpleGraph.deleteEdges_adj).mp hu
      obtain ⟨k, hk⟩ := R.transitive d0 ⟨(a, u), hu1⟩ h0f
      rw [Perm.pow_apply_eq_self_of_apply_eq_self h k] at hk
      have hbu : b = u := h0s.symm.trans (congrArg (fun d : G.Dart => d.snd) hk)
      apply hu2
      rw [hbu]
      exact Set.mem_singleton _)
    (by
      intro h u hu
      obtain ⟨hu1, hu2⟩ := (SimpleGraph.deleteEdges_adj).mp hu
      obtain ⟨k, hk⟩ := R.transitive d1 ⟨(b, u), hu1⟩ h1f
      rw [Perm.pow_apply_eq_self_of_apply_eq_self h k] at hk
      have hau : a = u := h1s.symm.trans (congrArg (fun d : G.Dart => d.snd) hk)
      apply hu2
      rw [hau]
      exact Set.mem_singleton_iff.mpr Sym2.eq_swap)
  have hisoG : Nat.card {v : V // ∀ u, ¬ G.Adj v u}
      = Set.ncard {v : V | ∀ u, ¬ G.Adj v u} := rfl
  have hisoG' : Nat.card {v : V // ∀ u, ¬ (G.deleteEdges {s(a, b)}).Adj v u}
      = Set.ncard {v : V | ∀ u, ¬ (G.deleteEdges {s(a, b)}).Adj v u} := rfl
  -- components and edges
  have hcc := card_connectedComponent_deleteEdge_le G a b
  have hE := card_edgeSet_deleteEdge G hab
  have hφcount : orbCount (fun d : G.Dart => R.σ d.symm) = orbCount φ :=
    orbCount_congr (Equiv.refl _) _ _ (fun d => (hφ d).symm)
  have hmerge : orbCount φ ≤ orbCount ψ + 1 := by
    rw [hψφ]
    exact orbCount_le_mul_swap φ d0 d1
  have hfaces : orbCount ψ + Nat.card {v : V // ∀ u, ¬ G.Adj v u}
      ≤ orbCount (fun d : (G.deleteEdges {s(a, b)}).Dart => R'.σ d.symm)
        + Nat.card {v : V // ∀ u, ¬ (G.deleteEdges {s(a, b)}).Adj v u} := by
    rw [hisoG, hisoG', hc4]
    by_cases hc0 : R.σ d0 = d0
    · by_cases hc1' : R.σ d1 = d1
      · simp only [hc0, hc1', ite_true] at hc1 hc2 hiso
        omega
      · simp only [hc0, hc1', ite_true, ite_false] at hc1 hc2 hiso
        omega
    · by_cases hc1' : R.σ d1 = d1
      · simp only [hc0, hc1', ite_true, ite_false] at hc1 hc2 hiso
        omega
      · simp only [hc0, hc1', ite_false] at hc1 hc2 hiso
        omega
  by_cases hsc : φ.SameCycle d0 d1
  · have hsplit : orbCount φ + 1 ≤ orbCount ψ := by
      rw [hψφ]
      exact orbCount_add_one_le_mul_swap φ hsc hd01
    unfold RotationSystem.Q
    rw [R.faces_eq, R'.faces_eq]
    omega
  · have hstep : ∀ k : ℕ,
        (G.deleteEdges {s(a, b)}).Reachable b ((φ ^ (k + 1)) d0).fst := by
      intro k
      induction k with
      | zero =>
        have hb : ((φ ^ (0 + 1)) d0).fst = b := by
          rw [zero_add, pow_one, hφ, R.fst_σ, hsymm0]
          exact h1f
        rw [hb]
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        obtain ⟨x, hx⟩ : ∃ x : G.Dart, x = (φ ^ (k + 1)) d0 := ⟨_, rfl⟩
        rw [← hx] at ih ⊢
        have hfst : (φ x).fst = x.snd := by
          rw [hφ, R.fst_σ]
          rfl
        rw [hfst]
        by_cases hx0 : x = d0
        · rw [hx0, h0s]
        · have hx1 : x ≠ d1 := by
            intro h
            apply hsc
            exact ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, ← hx]; exact h⟩
          have hadj : (G.deleteEdges {s(a, b)}).Adj x.fst x.snd := by
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨x.adj, ?_⟩
            intro hmem
            rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact hx0 (SimpleGraph.Dart.ext _ _ ((Prod.ext e1 e2).trans h0.symm))
            · exact hx1 (SimpleGraph.Dart.ext _ _ ((Prod.ext e1 e2).trans h1.symm))
          exact ih.trans hadj.reachable
    have hpos := orderOf_pos φ
    have hlast := hstep (orderOf φ - 1)
    rw [Nat.sub_add_cancel hpos, pow_orderOf_eq_one, Perm.one_apply, h0f] at hlast
    have hcc' := card_connectedComponent_deleteEdge_le_of_reachable G a b hlast.symm
    unfold RotationSystem.Q
    rw [R.faces_eq, R'.faces_eq]
    omega

/-- Every rotation system of the edgeless graph has Euler defect `0`. -/
theorem RotationSystem.Q_bot [Finite V] (R : RotationSystem (⊥ : SimpleGraph V)) :
    R.Q = 0 := by
  have hE : Nat.card (⊥ : SimpleGraph V).edgeSet = 0 := by
    rw [SimpleGraph.edgeSet_bot]
    simp
  have hC : Nat.card (⊥ : SimpleGraph V).ConnectedComponent = Nat.card V := by
    refine (Nat.card_congr
      (Equiv.ofBijective (⊥ : SimpleGraph V).connectedComponentMk ⟨?_, ?_⟩)).symm
    · intro u v h
      exact SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.exact h)
    · intro c
      exact SimpleGraph.ConnectedComponent.ind (fun v => ⟨v, rfl⟩) c
  have hI : Nat.card {v : V // ∀ u, ¬ (⊥ : SimpleGraph V).Adj v u} = Nat.card V :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ _ h => h)
  have hD : orbCount (fun d : (⊥ : SimpleGraph V).Dart => R.σ d.symm) = 0 := by
    have hempty : IsEmpty (⊥ : SimpleGraph V).Dart := ⟨fun d => d.adj⟩
    have : IsEmpty (Quot fun a b : (⊥ : SimpleGraph V).Dart => b = R.σ a.symm) :=
      ⟨fun q => by
        induction q using Quot.ind with
        | mk d => exact hempty.false d⟩
    exact Nat.card_of_isEmpty
  unfold RotationSystem.Q
  rw [R.faces_eq, hE, hC, hI, hD]
  push_cast
  ring

/-- **Monotonicity.**  A rotation system of `G` restricts to every spanning subgraph without
increasing the Euler defect. -/
theorem RotationSystem.exists_of_le_aux [Finite V] :
    ∀ (n : ℕ) (G : SimpleGraph V) (R : RotationSystem G) (G' : SimpleGraph V), G' ≤ G →
      Nat.card G.edgeSet = n → ∃ R' : RotationSystem G', R'.Q ≤ R.Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G R G' hle hn
    by_cases heq : G' = G
    · subst heq
      exact ⟨R, le_rfl⟩
    · have hex : ∃ a b, G.Adj a b ∧ ¬ G'.Adj a b := by
        by_contra hcon
        apply heq
        apply le_antisymm hle
        intro a b hab
        by_contra hnot
        exact hcon ⟨a, b, hab, hnot⟩
      obtain ⟨a, b, hab, hnab⟩ := hex
      obtain ⟨R1, hR1⟩ := R.exists_deleteEdge hab
      have hle1 : G' ≤ G.deleteEdges {s(a, b)} := by
        intro u v huv
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hle huv, ?_⟩
        intro hmem
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · apply hnab
          rw [← e1, ← e2]
          exact huv
        · apply hnab
          rw [← e1, ← e2]
          exact huv.symm
      have hcard := card_edgeSet_deleteEdge G hab
      obtain ⟨R', hR'⟩ := ih (Nat.card (G.deleteEdges {s(a, b)}).edgeSet) (by omega) _ R1 G'
        hle1 rfl
      exact ⟨R', hR'.trans hR1⟩

theorem RotationSystem.exists_of_le [Finite V] (R : RotationSystem G) {G' : SimpleGraph V}
    (h : G' ≤ G) : ∃ R' : RotationSystem G', R'.Q ≤ R.Q :=
  RotationSystem.exists_of_le_aux _ G R G' h rfl

/-- The Euler defect of a rotation system is nonnegative. -/
theorem RotationSystem.Q_nonneg [Finite V] (R : RotationSystem G) : 0 ≤ R.Q := by
  obtain ⟨R', hR'⟩ := R.exists_of_le (bot_le : (⊥ : SimpleGraph V) ≤ G)
  rw [R'.Q_bot] at hR'
  exact hR'

/-- The genus of a rotation system is half its Euler defect (rounded down). -/
theorem RotationSystem.two_mul_genus_le [Finite V] (R : RotationSystem G) :
    2 * (R.genus : ℤ) ≤ R.Q ∧ R.Q ≤ 2 * (R.genus : ℤ) + 1 := by
  have h := R.Q_nonneg
  unfold RotationSystem.Q at h ⊢
  unfold RotationSystem.genus
  omega

end PartC

/-! # Part D: splitting a rotation system along a disconnection, and the conclusion -/

section PartD

section Pullback

variable {U W : Type} {K : SimpleGraph U} {H : SimpleGraph W}

/-- For an embedding `f : K ↪g H` whose range is closed under adjacency, the darts of `K` are
the darts of `H` with tail in the range. -/
theorem exists_dartEquiv_of_closed (f : K ↪g H)
    (hcl : ∀ u w, H.Adj (f u) w → w ∈ Set.range f) :
    ∃ e : K.Dart ≃ {d : H.Dart // d.fst ∈ Set.range f},
      ∀ d, (e d : H.Dart).toProd = (f d.fst, f d.snd) := by
  let F : K.Dart → {d : H.Dart // d.fst ∈ Set.range f} := fun d =>
    ⟨⟨(f d.fst, f d.snd), f.map_adj_iff.mpr d.adj⟩, ⟨d.fst, rfl⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · intro d d' h
      have h' : (f d.fst, f d.snd) = (f d'.fst, f d'.snd) :=
        congrArg (fun x : {d : H.Dart // d.fst ∈ Set.range f} => x.1.toProd) h
      apply SimpleGraph.Dart.ext
      exact Prod.ext (f.injective (congrArg Prod.fst h')) (f.injective (congrArg Prod.snd h'))
    · rintro ⟨d, u, hu⟩
      obtain ⟨u', hu'⟩ := hcl u d.snd (by rw [hu]; exact d.adj)
      have hadj : K.Adj u u' := f.map_adj_iff.mp (by rw [hu, hu']; exact d.adj)
      exact ⟨⟨(u, u'), hadj⟩, Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext hu hu'))⟩
  exact ⟨Equiv.ofBijective F hF, fun d => rfl⟩

/-- Reachability is reflected by an embedding with closed range. -/
theorem reachable_of_closed (f : K ↪g H) (hcl : ∀ u w, H.Adj (f u) w → w ∈ Set.range f)
    {x w : W} (h : H.Reachable x w) :
    ∀ u, f u = x → ∃ u', f u' = w ∧ K.Reachable u u' := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact fun u hu => ⟨u, hu, SimpleGraph.Reachable.refl u⟩
  | @cons x y w hadj p ih =>
    intro u hu
    subst hu
    obtain ⟨u1, hu1⟩ := hcl u y hadj
    have hK : K.Adj u u1 := f.map_adj_iff.mp (by rw [hu1]; exact hadj)
    obtain ⟨u', h1, h2⟩ := ih u1 hu1
    exact ⟨u', h1, hK.reachable.trans h2⟩

/-- Pull a rotation system back along an embedding with closed range. -/
theorem RotationSystem.exists_pullback [Finite W] (R : RotationSystem H) (f : K ↪g H)
    (hcl : ∀ u w, H.Adj (f u) w → w ∈ Set.range f) :
    ∃ (e : K.Dart ≃ {d : H.Dart // d.fst ∈ Set.range f}) (R' : RotationSystem K),
      (∀ d, (e d : H.Dart).toProd = (f d.fst, f d.snd)) ∧
        ∀ d, (e (R'.σ d.symm) : H.Dart) = R.σ (e d : H.Dart).symm := by
  obtain ⟨e, he⟩ := exists_dartEquiv_of_closed f hcl
  obtain ⟨R', hR'⟩ := exists_rotationSystem_of_dartEquiv (G := H) (G' := K) f f.injective
    (fun d => d.fst ∈ Set.range f) e (fun d => congrArg Prod.fst (he d)) R.σ
    (fun d => by
      show (R.σ d).fst ∈ Set.range f ↔ d.fst ∈ Set.range f
      rw [R.fst_σ])
    R.fst_σ
    (fun d d' _ _ h => by
      obtain ⟨k, hk⟩ := R.transitive d d' h
      exact ⟨(k : ℤ), by rw [zpow_natCast]; exact hk⟩)
  refine ⟨e, R', he, fun d => ?_⟩
  rw [hR']
  congr 1
  apply SimpleGraph.Dart.ext
  rw [he]
  show (f d.snd, f d.fst) = (e d : H.Dart).toProd.swap
  rw [he]
  rfl

end Pullback

/-- **Additivity (as an inequality).**  If the vertex set of `H` is the disjoint union of the
ranges of two embeddings with no edges between the two ranges, a rotation system of `H`
splits into rotation systems of the two parts, and the Euler defects add up. -/
theorem RotationSystem.exists_pullback_pair {U₁ U₂ W : Type} [Finite W]
    {K₁ : SimpleGraph U₁} {K₂ : SimpleGraph U₂} {H : SimpleGraph W} (f₁ : K₁ ↪g H)
    (f₂ : K₂ ↪g H) (hcover : ∀ w, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂)
    (hdisj : ∀ u₁ u₂, f₁ u₁ ≠ f₂ u₂) (hno : ∀ u₁ u₂, ¬ H.Adj (f₁ u₁) (f₂ u₂))
    (R : RotationSystem H) :
    ∃ (R₁ : RotationSystem K₁) (R₂ : RotationSystem K₂), R₁.Q + R₂.Q ≤ R.Q := by
  have hfin₁ : Finite U₁ := Finite.of_injective f₁ f₁.injective
  have hfin₂ : Finite U₂ := Finite.of_injective f₂ f₂.injective
  have hfinD : Finite H.Dart := finite_dart H
  have hfinD₁ : Finite K₁.Dart := finite_dart K₁
  have hfinD₂ : Finite K₂.Dart := finite_dart K₂
  have hcl₁ : ∀ u w, H.Adj (f₁ u) w → w ∈ Set.range f₁ := by
    intro u w hadj
    rcases hcover w with h | ⟨u₂, rfl⟩
    · exact h
    · exact absurd hadj (hno u u₂)
  have hcl₂ : ∀ u w, H.Adj (f₂ u) w → w ∈ Set.range f₂ := by
    intro u w hadj
    rcases hcover w with ⟨u₁, rfl⟩ | h
    · exact absurd hadj.symm (hno u₁ u)
    · exact h
  obtain ⟨e₁, R₁, he₁, hR₁⟩ := R.exists_pullback f₁ hcl₁
  obtain ⟨e₂, R₂, he₂, hR₂⟩ := R.exists_pullback f₂ hcl₂
  refine ⟨R₁, R₂, ?_⟩
  -- vertices
  have hV : Nat.card W ≤ Nat.card U₁ + Nat.card U₂ := by
    have hsurj : Function.Surjective (Sum.elim f₁ f₂ : U₁ ⊕ U₂ → W) := by
      intro w
      rcases hcover w with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact ⟨Sum.inl u, hu⟩
      · exact ⟨Sum.inr u, hu⟩
    have := Nat.card_le_card_of_surjective _ hsurj
    rwa [Nat.card_sum] at this
  -- edges
  have hE : Nat.card K₁.edgeSet + Nat.card K₂.edgeSet ≤ Nat.card H.edgeSet := by
    have hinj : Function.Injective
        (Sum.elim f₁.mapEdgeSet f₂.mapEdgeSet : K₁.edgeSet ⊕ K₂.edgeSet → H.edgeSet) := by
      refine Function.Injective.sumElim f₁.mapEdgeSet.injective f₂.mapEdgeSet.injective ?_
      rintro ⟨s1, hs1⟩ ⟨s2, hs2⟩ h
      have h' : Sym2.map f₁ s1 = Sym2.map f₂ s2 := congrArg Subtype.val h
      induction s1 using Sym2.ind with
      | h x y =>
        have hx : f₁ x ∈ Sym2.map f₂ s2 := by
          rw [← h', Sym2.map_mk]
          exact Sym2.mem_mk_left _ _
        obtain ⟨u, -, hu⟩ := Sym2.mem_map.mp hx
        exact hdisj x u hu.symm
    have := Nat.card_le_card_of_injective _ hinj
    rwa [Nat.card_sum] at this
  -- connected components
  have hC : Nat.card K₁.ConnectedComponent + Nat.card K₂.ConnectedComponent
      ≤ Nat.card H.ConnectedComponent := by
    have hinj : Function.Injective
        (Sum.elim (SimpleGraph.ConnectedComponent.map f₁.toHom)
          (SimpleGraph.ConnectedComponent.map f₂.toHom) :
          K₁.ConnectedComponent ⊕ K₂.ConnectedComponent → H.ConnectedComponent) := by
      refine Function.Injective.sumElim ?_ ?_ ?_
      · intro c c' h
        induction c using SimpleGraph.ConnectedComponent.ind with
        | h u =>
          induction c' using SimpleGraph.ConnectedComponent.ind with
          | h u' =>
            have hr : H.Reachable (f₁ u) (f₁ u') := SimpleGraph.ConnectedComponent.exact h
            obtain ⟨u'', h1, h2⟩ := reachable_of_closed f₁ hcl₁ hr u rfl
            rw [f₁.injective h1] at h2
            exact SimpleGraph.ConnectedComponent.sound h2
      · intro c c' h
        induction c using SimpleGraph.ConnectedComponent.ind with
        | h u =>
          induction c' using SimpleGraph.ConnectedComponent.ind with
          | h u' =>
            have hr : H.Reachable (f₂ u) (f₂ u') := SimpleGraph.ConnectedComponent.exact h
            obtain ⟨u'', h1, h2⟩ := reachable_of_closed f₂ hcl₂ hr u rfl
            rw [f₂.injective h1] at h2
            exact SimpleGraph.ConnectedComponent.sound h2
      · intro c c' h
        induction c using SimpleGraph.ConnectedComponent.ind with
        | h u =>
          induction c' using SimpleGraph.ConnectedComponent.ind with
          | h u' =>
            have hr : H.Reachable (f₁ u) (f₂ u') := SimpleGraph.ConnectedComponent.exact h
            obtain ⟨u'', h1, -⟩ := reachable_of_closed f₁ hcl₁ hr u rfl
            exact hdisj u'' u' h1
    have := Nat.card_le_card_of_injective _ hinj
    rwa [Nat.card_sum] at this
  -- face orbits
  have hO : orbCount (fun d : H.Dart => R.σ d.symm)
      ≤ orbCount (fun d : K₁.Dart => R₁.σ d.symm)
        + orbCount (fun d : K₂.Dart => R₂.σ d.symm) := by
    let F : Quot (fun a b : K₁.Dart => b = R₁.σ a.symm) ⊕
        Quot (fun a b : K₂.Dart => b = R₂.σ a.symm) →
        Quot (fun a b : H.Dart => b = R.σ a.symm) :=
      Sum.elim
        (Quot.map (fun d => (e₁ d : H.Dart)) (fun a b hab => by rw [hab]; exact hR₁ a))
        (Quot.map (fun d => (e₂ d : H.Dart)) (fun a b hab => by rw [hab]; exact hR₂ a))
    have hF : Function.Surjective F := by
      intro q
      induction q using Quot.ind with
      | mk d =>
        rcases hcover d.fst with h | h
        · refine ⟨Sum.inl (Quot.mk _ (e₁.symm ⟨d, h⟩)), ?_⟩
          show Quot.mk _ ((e₁ (e₁.symm ⟨d, h⟩) : {d : H.Dart // d.fst ∈ Set.range f₁}) : H.Dart)
            = Quot.mk _ d
          rw [Equiv.apply_symm_apply]
        · refine ⟨Sum.inr (Quot.mk _ (e₂.symm ⟨d, h⟩)), ?_⟩
          show Quot.mk _ ((e₂ (e₂.symm ⟨d, h⟩) : {d : H.Dart // d.fst ∈ Set.range f₂}) : H.Dart)
            = Quot.mk _ d
          rw [Equiv.apply_symm_apply]
    have := Nat.card_le_card_of_surjective F hF
    rwa [Nat.card_sum] at this
  -- isolated vertices
  have hI : Nat.card {w : W // ∀ u, ¬ H.Adj w u}
      ≤ Nat.card {v : U₁ // ∀ u, ¬ K₁.Adj v u} + Nat.card {v : U₂ // ∀ u, ¬ K₂.Adj v u} := by
    let F : {v : U₁ // ∀ u, ¬ K₁.Adj v u} ⊕ {v : U₂ // ∀ u, ¬ K₂.Adj v u} →
        {w : W // ∀ u, ¬ H.Adj w u} :=
      Sum.elim
        (fun v => ⟨f₁ v.1, fun w hw => by
          obtain ⟨u', rfl⟩ := hcl₁ v.1 w hw
          exact v.2 u' (f₁.map_adj_iff.mp hw)⟩)
        (fun v => ⟨f₂ v.1, fun w hw => by
          obtain ⟨u', rfl⟩ := hcl₂ v.1 w hw
          exact v.2 u' (f₂.map_adj_iff.mp hw)⟩)
    have hF : Function.Surjective F := by
      rintro ⟨w, hw⟩
      rcases hcover w with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · exact ⟨Sum.inl ⟨u, fun u' hu' => hw (f₁ u') (f₁.map_adj_iff.mpr hu')⟩, rfl⟩
      · exact ⟨Sum.inr ⟨u, fun u' hu' => hw (f₂ u') (f₂.map_adj_iff.mpr hu')⟩, rfl⟩
    have := Nat.card_le_card_of_surjective F hF
    rwa [Nat.card_sum] at this
  unfold RotationSystem.Q
  rw [R.faces_eq, R₁.faces_eq, R₂.faces_eq]
  omega

/-! ## The conclusion -/

/-- Binary superadditivity of the genus over disjoint vertex sets. -/
theorem genusOn_add_le {V : Type} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (hAB : Disjoint A B) :
    genusOn G (A : Set V) + genusOn G (B : Set V)
      ≤ genusOn G ((A ∪ B : Finset V) : Set V) := by
  classical
  have hfinW : Finite ((A ∪ B : Finset V) : Set V) := (Finset.finite_toSet _).to_subtype
  have hfinA : Finite (A : Set V) := (Finset.finite_toSet _).to_subtype
  have hfinB : Finite (B : Set V) := (Finset.finite_toSet _).to_subtype
  obtain ⟨R, hR⟩ := exists_rotationSystem_genus_eq (G.induce ((A ∪ B : Finset V) : Set V))
  -- delete the edges between `A` and `B`
  let H1 : SimpleGraph ((A ∪ B : Finset V) : Set V) :=
    { Adj := fun u v => G.Adj u.1 v.1 ∧ (u.1 ∈ A ↔ v.1 ∈ A)
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h => h.1.ne rfl⟩ }
  have hle : H1 ≤ G.induce ((A ∪ B : Finset V) : Set V) := fun u v h => h.1
  obtain ⟨R1, hR1⟩ := R.exists_of_le hle
  have hA : ∀ u : (A : Set V), u.1 ∈ A := fun u => u.2
  have hB : ∀ u : (B : Set V), u.1 ∈ B := fun u => u.2
  have hBA : ∀ u : (B : Set V), u.1 ∉ A := fun u h => Finset.disjoint_left.mp hAB h (hB u)
  let f₁ : G.induce (A : Set V) ↪g H1 :=
    { toFun := fun u => ⟨u.1, Finset.mem_coe.mpr (Finset.mem_union_left B (hA u))⟩
      inj' := fun u u' h => Subtype.ext (congrArg (fun x : ((A ∪ B : Finset V) : Set V) => x.1) h)
      map_rel_iff' := by
        intro u u'
        constructor
        · intro h
          exact h.1
        · intro h
          exact ⟨h, iff_of_true (hA u) (hA u')⟩ }
  let f₂ : G.induce (B : Set V) ↪g H1 :=
    { toFun := fun u => ⟨u.1, Finset.mem_coe.mpr (Finset.mem_union_right A (hB u))⟩
      inj' := fun u u' h => Subtype.ext (congrArg (fun x : ((A ∪ B : Finset V) : Set V) => x.1) h)
      map_rel_iff' := by
        intro u u'
        constructor
        · intro h
          exact h.1
        · intro h
          exact ⟨h, iff_of_false (hBA u) (hBA u')⟩ }
  have hcover : ∀ w, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂ := by
    intro w
    rcases Finset.mem_union.mp (Finset.mem_coe.mp w.2) with h | h
    · exact Or.inl ⟨⟨w.1, h⟩, Subtype.ext rfl⟩
    · exact Or.inr ⟨⟨w.1, h⟩, Subtype.ext rfl⟩
  have hdisj : ∀ u₁ u₂, f₁ u₁ ≠ f₂ u₂ := by
    intro u₁ u₂ h
    have h' : u₁.1 = u₂.1 := congrArg (fun x : ((A ∪ B : Finset V) : Set V) => x.1) h
    exact hBA u₂ (h' ▸ hA u₁)
  have hno : ∀ u₁ u₂, ¬ H1.Adj (f₁ u₁) (f₂ u₂) := by
    intro u₁ u₂ h
    exact hBA u₂ (h.2.mp (hA u₁))
  obtain ⟨R₁, R₂, hQ⟩ := RotationSystem.exists_pullback_pair f₁ f₂ hcover hdisj hno R1
  have hgA : genusOn G (A : Set V) ≤ R₁.genus :=
    ciInf_le' (fun R' : RotationSystem (G.induce (A : Set V)) => R'.genus) R₁
  have hgB : genusOn G (B : Set V) ≤ R₂.genus :=
    ciInf_le' (fun R' : RotationSystem (G.induce (B : Set V)) => R'.genus) R₂
  have hgS : genusOn G ((A ∪ B : Finset V) : Set V) = R.genus := hR.symm
  have h1 := R₁.two_mul_genus_le
  have h2 := R₂.two_mul_genus_le
  have h3 := R.two_mul_genus_le
  rw [hgS]
  omega

/-- **The orientable genus is superadditive over pairwise disjoint induced subgraphs.** -/
theorem genusSuperadditive : GenusSuperadditive := by
  intro V G S k
  classical
  induction k generalizing S with
  | zero =>
    intro T _ _
    rw [Fin.sum_univ_zero]
    exact Nat.zero_le _
  | succ k ih =>
    intro T hsub hdisj
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (S \ T (Fin.last k)) (fun i => T i.castSucc)
      (fun i => Finset.subset_sdiff.mpr
        ⟨hsub _, hdisj _ _ (Fin.castSucc_lt_last i).ne⟩)
      (fun i j hij => hdisj _ _ (fun h => hij (Fin.castSucc_injective k h)))
    have h2 := genusOn_add_le G (S \ T (Fin.last k)) (T (Fin.last k)) Finset.sdiff_disjoint
    rw [Finset.sdiff_union_of_subset (hsub (Fin.last k))] at h2
    exact (Nat.add_le_add_right h1 _).trans h2

end PartD

end GenusReadBounds
