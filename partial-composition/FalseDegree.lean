module

public import FalseRounds
public import Mathlib.Data.Finset.Max

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.FalseSide
open Finset
open scoped Classical
variable {I : Type} [Fintype I] {f : Cube I → Prop} {w d : ℕ}

def total (f : Cube I → Prop) : Promise (Cube I) := fun z => some (decide (f z))

lemma exact_bound (tree : Tree f (fun _ => True) d) : bdeg (total f) ≤ d := by
  obtain ⟨p,deg,h⟩ := tree.polynomial
  refine minimum (p:=fun x => 2*p x-1) ⟨(deg.smul 2).sub (Deg.constant 1),?_,?_⟩
  · intro x
    simp only [h x trivial]
    split <;> norm_num
  intro x b hb
  change some (decide (f x)) = some b at hb
  obtain rfl := Option.some.inj hb
  simp only [h x trivial]
  by_cases e : f x <;> norm_num [sgn,e]

/-- The maximizing false input can be chosen coordinatewise maximal,
    not merely maximal among inputs of a prescribed Hamming weight. -/
theorem witness (width : Width f w) (pos : 0 < bdeg (total f)) :
    ∃ z, Maximal (fun y => ¬f y) z ∧
      (∀ y, Maximal (fun a => ¬f a) y → (zeros y).card ≤ (zeros z).card) ∧
      bdeg (total f) ≤ (zeros z).card*w := by
  have hit : ∃ x, ¬ f x := by
    by_contra! h
    exact pos.not_ge (exact_bound (.stop true fun x _ => ⟨fun _ => rfl,fun _ => h x⟩))
  obtain ⟨x,hx⟩ := hit
  obtain ⟨v,_,hv⟩ := extend hx
  let s := univ.filter fun y => Maximal (fun a => ¬ f a) y
  have mem (a) : a ∈ s ↔ Maximal (fun y => ¬ f y) a := by simp [s]
  obtain ⟨z,hz,high⟩ := s.exists_max_image (fun a => (zeros a).card) ⟨v,(mem v).mpr hv⟩
  have bound := fun y hy => high y ((mem y).mpr hy)
  exact ⟨z,(mem z).mp hz,bound,exact_bound (deterministic width _ bound)⟩

end PartialComposition.Pattern.FalseSide
