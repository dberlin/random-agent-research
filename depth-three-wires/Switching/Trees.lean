import Mathlib
import Switching.Count

/-!
# Operations on letter trees

* `LTree.pull T σ`: the tree of `w ↦ T.eval (subst σ w)` for a substitution `σ` that replaces
  every position by a constant letter or by a position of another set.
* `LTree.xorB b T`: negate the leaves if `b`.
* `LTree.terms T ρ`: the equality terms of the accepting paths.
-/

namespace DepthThree
namespace Switching

open Classical

variable {ι ι' α : Type}

/-- A substitution: every position of `ι` becomes a constant letter or a position of `ι'`. -/
def subst (σ : ι → α ⊕ ι') (w : ι' → α) : ι → α := fun p => Sum.elim id w (σ p)

namespace LTree

/-- Pull a tree back along a substitution. -/
def pull : LTree ι α → (ι → α ⊕ ι') → LTree ι' α
  | leaf b, _ => leaf b
  | node p ch, σ =>
    match σ p with
    | Sum.inl a => pull (ch a) σ
    | Sum.inr q => node q (fun a => pull (ch a) σ)

theorem pull_eval (T : LTree ι α) (σ : ι → α ⊕ ι') (w : ι' → α) :
    (T.pull σ).eval w = T.eval (subst σ w) := by
  induction T with
  | leaf b => rfl
  | node p ch ih =>
    cases h : σ p with
    | inl a => simp only [pull, h, eval, subst, Sum.elim_inl, id]; exact ih a
    | inr q => simp only [pull, h, eval, subst, Sum.elim_inr]; exact ih (w q)

theorem pull_depth [Fintype α] (T : LTree ι α) (σ : ι → α ⊕ ι') :
    (T.pull σ).depth ≤ T.depth := by
  induction T with
  | leaf b => exact le_rfl
  | node p ch ih =>
    cases h : σ p with
    | inl a =>
      simp only [pull, h]
      exact (ih a).trans (LTree.depth_child_lt p ch a).le
    | inr q =>
      simp only [pull, h, depth_node]
      have : Finset.univ.sup (fun a => ((ch a).pull σ).depth)
          ≤ Finset.univ.sup (fun a => (ch a).depth) :=
        Finset.sup_mono_fun (fun a _ => ih a)
      omega

/-- Negate the output if `b`. -/
def xorB (b : Bool) : LTree ι α → LTree ι α
  | leaf c => leaf (xor b c)
  | node p ch => node p (fun a => xorB b (ch a))

theorem xorB_eval (b : Bool) (T : LTree ι α) (w : ι → α) :
    (T.xorB b).eval w = xor b (T.eval w) := by
  induction T with
  | leaf c => rfl
  | node p ch ih => simp only [xorB, eval]; exact ih (w p)

theorem xorB_depth [Fintype α] (b : Bool) (T : LTree ι α) : (T.xorB b).depth = T.depth := by
  induction T with
  | leaf c => rfl
  | node p ch ih => simp only [xorB, depth_node, ih]

/-- The equality terms of the accepting paths that are consistent with `ρ`; positions fixed by
`ρ` contribute no condition. -/
noncomputable def terms [Fintype α] : LTree ι α → (ι → Option α) → DNF ι α
  | leaf b, _ => if b then [[]] else []
  | node p ch, ρ =>
    match ρ p with
    | some a => terms (ch a) ρ
    | none => (Finset.univ : Finset α).toList.flatMap
        (fun a => (terms (ch a) (Function.update ρ p (some a))).map (fun t => (p, a) :: t))

theorem fill_update (ρ : ι → Option α) (p : ι) (w : ι → α) (h : ρ p = none) :
    fill (Function.update ρ p (some (w p))) w = fill ρ w := by
  funext q
  by_cases hq : q = p
  · subst hq; simp [fill, h]
  · simp [fill, Function.update_of_ne hq]

theorem terms_holds [Fintype α] (T : LTree ι α) (ρ : ι → Option α) (w : ι → α) :
    DNF.holds (T.terms ρ) w ↔ T.eval (fill ρ w) = true := by
  induction T generalizing ρ with
  | leaf b => cases b <;> simp [terms, DNF.holds, Term.holds, eval]
  | node p ch ih =>
    cases h : ρ p with
    | some a =>
      have : fill ρ w p = a := by simp [fill, h]
      simp only [terms, h, eval, this]
      exact ih a ρ
    | none =>
      have hp : fill ρ w p = w p := by simp [fill, h]
      simp only [terms, h, eval, hp]
      constructor
      · rintro ⟨t, ht, hh⟩
        obtain ⟨a, -, ht⟩ := List.mem_flatMap.1 ht
        obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
        have ha : w p = a := hh (p, a) List.mem_cons_self
        subst ha
        have := (ih (w p) (Function.update ρ p (some (w p)))).1
          ⟨t', ht', fun x hx => hh x (List.mem_cons_of_mem _ hx)⟩
        rwa [fill_update ρ p w h] at this
      · intro he
        rw [← fill_update ρ p w h] at he
        obtain ⟨t', ht', hh⟩ := (ih (w p) (Function.update ρ p (some (w p)))).2 he
        refine ⟨(p, w p) :: t', List.mem_flatMap.2 ⟨w p, by simp, List.mem_map.2 ⟨t', ht', rfl⟩⟩,
          ?_⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · rfl
        · exact hh x hx

theorem terms_spec [Fintype α] (T : LTree ι α) (ρ : ι → Option α) :
    ∀ t ∈ T.terms ρ, t.length ≤ T.depth ∧ (t.map Prod.fst).Nodup ∧ ∀ x ∈ t, ρ x.1 = none := by
  induction T generalizing ρ with
  | leaf b =>
    intro t ht
    cases b
    · simp [terms] at ht
    · simp only [terms, ↓reduceIte, List.mem_singleton] at ht
      subst ht; simp
  | node p ch ih =>
    intro t ht
    cases h : ρ p with
    | some a =>
      simp only [terms, h] at ht
      obtain ⟨h1, h2, h3⟩ := ih a ρ t ht
      exact ⟨h1.trans (depth_child_lt p ch a).le, h2, h3⟩
    | none =>
      simp only [terms, h] at ht
      obtain ⟨a, -, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
      obtain ⟨h1, h2, h3⟩ := ih a (Function.update ρ p (some a)) t' ht'
      have hne : ∀ x ∈ t', x.1 ≠ p := by
        intro x hx hxp
        have := h3 x hx
        rw [hxp] at this
        simp at this
      refine ⟨?_, ?_, ?_⟩
      · have := depth_child_lt p ch a
        simp only [List.length_cons]; omega
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, h2⟩
        intro hmem
        obtain ⟨x, hx, hxp⟩ := List.mem_map.1 hmem
        exact hne x hx hxp
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h
        · have := h3 x hx
          rwa [Function.update_of_ne (hne x hx)] at this

theorem terms_length [Fintype α] [Nonempty α] (T : LTree ι α) (ρ : ι → Option α) :
    (T.terms ρ).length ≤ Fintype.card α ^ T.depth := by
  have hσ : 1 ≤ Fintype.card α := Fintype.card_pos
  induction T generalizing ρ with
  | leaf b => cases b <;> simp [terms, depth]
  | node p ch ih =>
    have hmono : ∀ a, Fintype.card α ^ (ch a).depth
        ≤ Fintype.card α ^ ((node p ch).depth - 1) := fun a =>
      Nat.pow_le_pow_right hσ (by have := depth_child_lt p ch a; omega)
    have hpos : 1 ≤ (node p ch).depth := by rw [depth_node]; omega
    cases h : ρ p with
    | some a =>
      simp only [terms, h]
      exact (ih a ρ).trans ((hmono a).trans (Nat.pow_le_pow_right hσ (by omega)))
    | none =>
      simp only [terms, h, List.length_flatMap, List.length_map]
      have hle : ∀ x ∈ (Finset.univ : Finset α).toList.map
          (fun a => ((ch a).terms (Function.update ρ p (some a))).length),
          x ≤ Fintype.card α ^ ((node p ch).depth - 1) := by
        intro x hx
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
        exact (ih a _).trans (hmono a)
      have := List.sum_le_length_nsmul _ _ hle
      rw [List.length_map, Finset.length_toList, Finset.card_univ, smul_eq_mul] at this
      refine this.trans ?_
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hσ (by omega)

theorem sum_map_flatMap {γ β R : Type} [AddCommMonoid R] (l : List γ) (f : γ → List β)
    (h : β → R) : ((l.flatMap f).map h).sum = (l.map (fun a => ((f a).map h).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Exactly one term holds when the tree accepts, none otherwise. -/
theorem terms_sum [Fintype α] {R : Type} [CommSemiring R] (T : LTree ι α) (ρ : ι → Option α)
    (w : ι → α) :
    ((T.terms ρ).map (fun t => if Term.holds t w then (1 : R) else 0)).sum
      = if T.eval (fill ρ w) = true then 1 else 0 := by
  induction T generalizing ρ with
  | leaf b => cases b <;> simp [terms, Term.holds, eval]
  | node p ch ih =>
    cases h : ρ p with
    | some a =>
      have : fill ρ w p = a := by simp [fill, h]
      simp only [terms, h, eval, this]
      exact ih a ρ
    | none =>
      have hp : fill ρ w p = w p := by simp [fill, h]
      simp only [terms, h, eval, hp]
      rw [sum_map_flatMap]
      have hterm : ∀ a : α, ((((ch a).terms (Function.update ρ p (some a))).map
          (fun t => (p, a) :: t)).map (fun t => if Term.holds t w then (1 : R) else 0)).sum
          = if a = w p then (if (ch (w p)).eval (fill ρ w) = true then 1 else 0)
            else 0 := by
        intro a
        rw [List.map_map]
        by_cases ha : a = w p
        · subst ha
          rw [ite_eq_left_of_eq_true _ _ (eq_self _), ← fill_update ρ p w h, ← ih (w p)]
          congr 1
          apply List.map_congr_left
          intro t _
          have : Term.holds ((p, w p) :: t) w ↔ Term.holds t w := by
            simp [Term.holds]
          simp [this]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
          apply List.sum_eq_zero
          intro x hx
          obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
          have : ¬ Term.holds ((p, a) :: t) w := fun hh =>
            ha (hh (p, a) List.mem_cons_self).symm
          simp [this]
      simp only [hterm]
      rw [Finset.sum_map_toList]
      simp

end LTree

end Switching
end DepthThree
