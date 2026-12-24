module
public import WeightedPhysical
public import WeightedHalves
public import WeightedShells
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted

/-- A single finite real witness for the entire original layered promise.
The formula allows zero costs, and the legal layers need not be contiguous. -/
theorem formula_witness {n : ℕ} {f : Promise (Cube (Fin n))} (layer : Layered f)
    (w : Fin n → ℕ) (order : Antitone w) :
    HasWitness (fun i => (w i : ℝ)) {x | f x = some false} {y | f y = some true}
      (153600 * formula f w) := by
  obtain ⟨h,hn,cap,price⟩ := projected_bound f w order
  have nn := formula_nonneg f w
  have pos : ∀ i, 0 ≤ suffix w h i := fun _ => Nat.cast_nonneg _
  have dec : Antitone (suffix w h) := by
    intro i j ij
    apply Nat.cast_le.mpr
    exact order (Nat.add_le_add_left (show i.val ≤ j.val from ij) h)
  have light : ∀ i, suffix w h i ≤ 5/4 * formula f w := fun i => by linarith [cap i]
  rw [show 153600 * formula f w = 122880 * (5/4 * formula f w) by ring]
  apply HasWitness.restore (h:=h) _ layer hn
  exact both_halves pos (by positivity) (Shell.half pos dec light (by positivity))
    (fun _ hx _ hy => price _ _ hx hy)

#check formula_witness
#print axioms formula_witness
end PartialComposition.Weighted
