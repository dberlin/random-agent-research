module

public import PromisePopulationBound
public import Mathlib.GroupTheory.Perm.Support

@[expose] public section
noncomputable section
namespace PartialComposition.Population
open Finset BinExtraction Weighted ParityReset Equiv Equiv.Perm
open scoped Classical
variable {I : Type} [Fintype I] {w : I → ℕ} {f : Promise (Cube I)} {h : ℕ} {c : I → Fin h}

/-- The paper's symmetry can be checked a pair at a time. The equality
is in `Option Bool`, so it constrains both labels and promise membership. -/
def Swaps (w : I → ℕ) (f : Promise (Cube I)) (c : I → Fin h) :=
  ∀ i j, c i = c j → Nat.log 2 (w i) = Nat.log 2 (w j) →
    ∀ z, f (z ∘ Equiv.swap i j) = f z

omit [Fintype I] in
lemma swap_preserves {A : Type} (a : I → A) {i j : I} (e : a i = a j) (x : I) :
    a (Equiv.swap i j x) = a x := by
  by_cases left : x = i
  · subst x; rw [swap_apply_left,e]
  by_cases right : x = j
  · subst x; rw [swap_apply_right,e]
  rw [swap_apply_of_ne_of_ne left right]

lemma symmetric_iff_swaps : Symmetric w f c ↔ Swaps w f c := by
  constructor
  · intro sym i j col log
    exact sym _ (swap_preserves c col) (swap_preserves (fun x => Nat.log 2 (w x)) log)
  intro single
  have reduce (n : ℕ) : ∀ σ : Equiv.Perm I, σ.support.card = n → (∀ i, c (σ i) = c i) →
      (∀ i, Nat.log 2 (w (σ i)) = Nat.log 2 (w i)) → ∀ z, f (z ∘ σ) = f z := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro σ card col log z
      by_cases all : ∀ i, σ i = i
      · have idn : σ = 1 := Equiv.ext all
        rw [idn]; rfl
      obtain ⟨i,hi⟩ := not_forall.mp all
      let τ := Equiv.swap i (σ i) * σ
      have lt : τ.support.card < n := (card_support_swap_mul hi).trans_eq card
      have a (x) : c (τ x) = c x := (swap_preserves c (col i).symm (σ x)).trans (col x)
      have b (x) : Nat.log 2 (w (τ x)) = Nat.log 2 (w x) :=
        (swap_preserves (fun y => Nat.log 2 (w y)) (log i).symm (σ x)).trans (log x)
      have e := ih _ lt τ rfl a b (z ∘ Equiv.swap i (σ i))
      change f (z ∘ ⇑(Equiv.swap i (σ i) * (Equiv.swap i (σ i) * σ))) = _ at e
      rw [swap_mul_self_mul] at e
      exact e.trans (single i (σ i) (col i).symm (log i).symm z)
  exact fun σ => reduce _ σ rfl

/-- No joint permutation assumption, no symmetry of the physical blocks,
and no ambient-degree or positive lower bound on population sizes. -/
theorem from_swaps {J : I → Type} [∀ i, Fintype (J i)]
    (g : ∀ i, Promise (Cube (J i))) (both : ∀ i, Unbounded.Nonconstant (g i))
    (single : Swaps (actual g) f c) :
    price (actual g) f ≤ (104*charge*3^6) * height h * degree (blocks J) (composition f g) :=
  reverse_population f g both (symmetric_iff_swaps.mpr single)

end PartialComposition.Population
