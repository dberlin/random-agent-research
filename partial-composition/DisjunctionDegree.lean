module

public import DisjunctionWitness
import all ResidualWildcard

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.TotalOr
open Finset Weighted
open scoped Classical
variable {n : ℕ} {J : Fin n → Type} (g : ∀ i, Promise (Cube (J i)))

private lemma filled (x : Blocks J) (v : Bool) :
    agrees g x (fun i => (g i (x i)).getD v) := by
  intro i b h
  change (g i (x i)).getD v = b
  rw [h]
  rfl

lemma positive_iff (x : Blocks J) :
    wildcard (problem n) g x = some true ↔ ∃ i, g i (x i) = some true := by
  rw [Residual.forced]
  constructor
  · intro all
    obtain ⟨i,hi⟩ := one_at (all _ (filled g x false))
    exact ⟨i,by cases e : g i (x i) <;> simp [e] at hi ⊢; exact hi⟩
  rintro ⟨i,h⟩ y hy
  exact congrArg some (decide_eq_true (show ∃ j, y j = true from ⟨i,hy _ _ h⟩))

lemma negative_iff (x : Blocks J) :
    wildcard (problem n) g x = some false ↔ ∀ i, g i (x i) = some false := by
  rw [Residual.forced]
  constructor
  · intro all i
    have h := all _ (filled g x true)
    have no : ¬ ∃ j, (g j (x j)).getD true = true := of_decide_eq_false (Option.some.inj h)
    have bad := fun e => no ⟨i,e⟩
    cases e : g i (x i) with
    | none => exact (bad (by rw [e]; rfl)).elim
    | some b =>
      cases b
      · rfl
      exact (bad (by rw [e]; rfl)).elim
  intro no y hy
  have zero : ¬ ∃ j, y j = true := by
    rintro ⟨i,h⟩
    exact Bool.false_ne_true ((hy i false (no i)).symm.trans h)
  exact congrArg some (decide_eq_false zero)

/-- The OR example in the introduction, with arbitrary unequal block
    domains and input order. The same constants work for the ordinary
    and forced versions, including the vacuous zero-block OR. -/
theorem euclidean_degree [∀ i, Fintype (J i)] (both : ∀ i, Nonconstant (g i)) :
    let L := Real.sqrt (∑ i, (bdeg (g i):ℝ)^2)
    L ≤ 192 * 3^12 * (degree (blocks J) (composition (problem n) g) : ℝ) ∧
      degree (blocks J) (composition (problem n) g) ≤ degree (blocks J) (wildcard (problem n) g) ∧
      (degree (blocks J) (wildcard (problem n) g):ℝ) ≤ 56700*L := by
  have pos (i) := bdeg_pos (both i)
  exact ⟨star_lower g pos,degree_mono _ (composition_le_wildcard _ _),
    (vectors _ (fun i => Nat.cast_pos.mpr (pos i))).upper g pos (Real.sqrt_nonneg _)⟩

end PartialComposition.Unbounded.TotalOr
