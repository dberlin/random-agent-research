module

public import MaskList
public import SpliceTree
public import CylinderCount

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical
noncomputable section

variable {A X : Type} [Fintype X] {n Q : ℕ}

abbrev Donors (n : ℕ) (A : Type) := Fin n → A

/-- Coordinates covered by the first `i` roles. -/
def before (mask : Fin n → A → Finset X) (w : Donors n A) (i : Fin n) : Finset X :=
  (univ.filter (· < i)).biUnion (fun j => mask j (w j))

/-- After stripping off roles later than `i`, this is the residual domain. -/
def residual (mask : Fin n → A → Finset X) (w : Donors n A) (i : Fin n) : Finset X :=
  ((univ.filter (i < ·)).biUnion (fun j => mask j (w j)))ᶜ

/-- Canonical assignment even on a prefix that cannot be completed. -/
def paint (f : A → X → Bool) (mask : Fin n → A → Finset X) (w : Donors n A)
    (i : Fin n) (x : X) : Bool :=
  decide (∃ j < i, x ∈ mask j (w j) ∧ f (w j) x = true)

def heavy (f : A → X → Bool) (s : Finset A) (Q : ℕ) (r : Finset X) (g : X → Bool) : Finset A :=
  s.filter fun a => (Fintype.card X : ℤ) < (Q : ℤ) * |dot r g (f a)|

def avoid (f : A → X → Bool) (mask : Fin n → A → Finset X) (s : Finset A) (Q : ℕ)
    (i : Fin n) (w : Donors n A) : Finset A :=
  heavy f s Q (before mask w i) (paint f mask w i)

theorem avoid_prefix (f : A → X → Bool) (mask : Fin n → A → Finset X) (s : Finset A)
    (Q : ℕ) (i : Fin n) (w z : Donors n A) (eq : ∀ j < i, w j = z j) :
    avoid f mask s Q i w = avoid f mask s Q i z := by
  have hm : before mask w i = before mask z i := by
    apply biUnion_congr rfl
    intro j hj
    rw [eq j (mem_filter.mp hj).2]
  have hp : paint f mask w i = paint f mask z i := by
    funext x
    unfold paint
    apply decide_eq_decide.mpr
    exact exists_congr fun j => and_congr_right fun hj => by rw [eq j hj]
  unfold avoid
  rw [hm, hp]

theorem residual_suffix (mask : Fin n → A → Finset X) (i : Fin n) (w z : Donors n A)
    (eq : ∀ j > i, w j = z j) : residual mask w i = residual mask z i := by
  unfold residual
  congr 1
  apply biUnion_congr rfl
  intro j hj
  rw [eq j (mem_filter.mp hj).2]

/-- No donor distinctness or prefix condition is part of the gluing hypothesis. -/
structure Trace (f : A → X → Bool) (mask : Fin n → A → Finset X) (Q : ℕ)
    (w : Donors n A) (h : X → Bool) : Prop where
  disjoint : Pairwise (fun i j => Disjoint (mask i (w i)) (mask j (w j)))
  agrees : ∀ i, ∀ x ∈ mask i (w i), h x = f (w i) x
  omitted : Q * (univ.biUnion fun i => mask i (w i))ᶜ.card ≤ Fintype.card X
  large : ∀ i, 3 * Fintype.card X < Q * (mask i (w i)).card

#check Trace
#print axioms avoid_prefix
#print axioms residual_suffix
end
end AdaptiveMCSP
