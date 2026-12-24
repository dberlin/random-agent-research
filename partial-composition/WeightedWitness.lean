module
public import WeightedCauchy
public import WeightedCompare
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
open scoped Classical
open scoped InnerProductSpace

/-- The summands in a cover need not have equal dimensions. -/
structure Room where
  E : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]

attribute [instance] Room.normed Room.inner Room.finite

variable {N : ℕ} {v : Fin N → ℝ} {A C : Set (Cube (Fin N))} {B : ℝ}

def HasWitness (v : Fin N → ℝ) (A C : Set (Cube (Fin N))) (B : ℝ) : Prop :=
  ∃ H : Room, ∃ U V : Cube (Fin N) → Fin N → H.E,
    (∀ x ∈ A, ∑ i, v i * ‖U x i‖ ^ 2 ≤ B) ∧
    (∀ y ∈ C, ∑ i, v i * ‖V y i‖ ^ 2 ≤ B) ∧
    ∀ x ∈ A, ∀ y ∈ C, ∑ i ∈ univ.filter (fun i => x i ≠ y i), ⟪U x i, V y i⟫_ℝ = 1

theorem HasWitness.vacuous (hb : 0 ≤ B) (empty : ¬ (A.Nonempty ∧ C.Nonempty)) :
    HasWitness v A C B := by
  refine ⟨{ E := ℝ }, 0, 0, fun _ _ => ?_, fun _ _ => ?_, fun x hx y hy => ?_⟩
  · simpa using hb
  · simpa using hb
  · exact (empty ⟨⟨x,hx⟩,⟨y,hy⟩⟩).elim

theorem HasWitness.glue {R : Type} [Fintype R] (L T : R → Set (Cube (Fin N))) (W : R → ℝ)
    (pieces : ∀ r, HasWitness v (L r) (T r) (W r))
    (cover : ∀ x ∈ A, ∀ y ∈ C, ∃! r, x ∈ L r ∧ y ∈ T r)
    (left : ∀ x ∈ A, ∑ r ∈ univ.filter (fun r => x ∈ L r), W r ≤ B)
    (right : ∀ y ∈ C, ∑ r ∈ univ.filter (fun r => y ∈ T r), W r ≤ B) :
    HasWitness v A C B := by
  choose H U V hu hv h using pieces
  refine ⟨{ E := PiLp 2 (fun r => (H r).E) }, rectangleSlots L U, rectangleSlots T V,
    fun x hx => ?_, fun y hy => ?_, fun x hx y hy => ?_⟩
  · exact (rectangleSlots_cost v L U x W (fun r => hu r x)).trans (left x hx)
  · exact (rectangleSlots_cost v T V y W (fun r => hv r y)).trans (right y hy)
  · exact rectangleSlots_inner L T U V x y (cover x hx y hy) (fun r xr => h r x xr y)

/-- It suffices to control the price at every actual pair. The smallest
realized distance provides one common positive window for the rectangle. -/
theorem HasWitness.rectangle (pos : ∀ i, 0 ≤ v i) (hb : 0 ≤ B) (m : ℕ)
    (small : ∀ x ∈ A, (sites x).card ≤ 2*m) (small' : ∀ y ∈ C, (sites y).card ≤ 2*m)
    (price : ∀ x ∈ A, ∀ y ∈ C, (sites x).card ≠ (sites y).card ∧
      gauge v m ≤ (Nat.dist (sites x).card (sites y).card : ℝ) * B) :
    HasWitness v A C (24*B) := by
  by_cases active : A.Nonempty ∧ C.Nonempty
  · have ex : ∃ d : ℕ, ∃ x ∈ A, ∃ y ∈ C, Nat.dist (sites x).card (sites y).card = d := by
      obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := active
      exact ⟨_, x, hx, y, hy, rfl⟩
    obtain ⟨a,ha,b,hb',eq⟩ := Nat.find_spec ex
    obtain ⟨ne,le⟩ := price a ha b hb'
    rw [eq] at le
    have hd : 0 < (Nat.find ex : ℝ) := by
      rw [← eq]; exact_mod_cast (show 0 < Nat.dist (sites a).card (sites b).card by
        unfold Nat.dist; omega)
    obtain ⟨U,V,hu,hv,h⟩ := Window.rectangle_witness v pos m hd
    have cost : 3 * (8 / (Nat.find ex : ℝ)) * gauge v m ≤ 24*B := by
      rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hd]
      linarith
    refine ⟨{ E := Window.Space (N+⌈(Nat.find ex : ℝ)/2⌉₊) }, U,V,
      fun x hx => (hu x (small x hx)).trans cost, fun y hy => (hv y (small' y hy)).trans cost,
      fun x hx y hy => h x y (small x hx) (small' y hy) ?_⟩
    exact Nat.cast_le.mpr (Nat.find_min' ex ⟨x,hx,y,hy,rfl⟩)
  · exact .vacuous (by positivity) active

#check HasWitness.glue
#print axioms HasWitness.glue
#check HasWitness.rectangle
#print axioms HasWitness.rectangle
end PartialComposition.Weighted
