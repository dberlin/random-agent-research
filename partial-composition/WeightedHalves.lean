module
public import WeightedWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
open scoped Classical

variable {N : ℕ}

private def invertBits (x : Cube (Fin N)) : Cube (Fin N) := fun i => !(x i)

private theorem invert_card (x : Cube (Fin N)) :
    (sites (invertBits x)).card = N - (sites x).card := by
  have eq : sites (invertBits x) = (sites x)ᶜ := by
    ext i
    simp [sites, invertBits]
  rw [eq, card_compl, Fintype.card_fin]

private theorem pull_invert {v : Fin N → ℝ} {A C : Set (Cube (Fin N))} {B : ℝ}
    (h : HasWitness v (invertBits '' A) (invertBits '' C) B) : HasWitness v A C B := by
  obtain ⟨H,U,V,hu,hv,eq⟩ := h
  refine ⟨H, U ∘ invertBits, V ∘ invertBits, fun x hx => hu _ ⟨x,hx,rfl⟩,
    fun y hy => hv _ ⟨y,hy,rfl⟩, fun x hx y hy => ?_⟩
  simpa [invertBits] using eq _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩

/-- Complement the upper rectangle and use the full scale on the two crossing rectangles. -/
theorem both_halves {N : ℕ} {v : Fin N → ℝ} {B : ℝ} {A C : Set (Cube (Fin N))}
    (pos : ∀ i, 0 ≤ v i) (hb : 0 ≤ B)
    (half : ∀ L T : Set (Cube (Fin N)), (∀ x ∈ L, 2*(sites x).card ≤ N) →
      (∀ y ∈ T, 2*(sites y).card ≤ N) →
      (∀ x ∈ L, ∀ y ∈ T, (sites x).card ≠ (sites y).card ∧
        gauge v (max (sites x).card (sites y).card) ≤ (Nat.dist (sites x).card (sites y).card : ℝ)*B) →
      HasWitness v L T (30720*B))
    (price : ∀ x ∈ A, ∀ y ∈ C, (sites x).card ≠ (sites y).card ∧
      gauge v (min (max (sites x).card (sites y).card) (N-min (sites x).card (sites y).card)) ≤
        (Nat.dist (sites x).card (sites y).card : ℝ)*B) : HasWitness v A C (122880*B) := by
  let low (x : Cube (Fin N)) := decide (2*(sites x).card ≤ N)
  let L (r : Bool × Bool) := {x ∈ A | low x = r.1}
  let T (r : Bool × Bool) := {y ∈ C | low y = r.2}
  have bound (x : Cube (Fin N)) : (sites x).card ≤ N := by
    simpa using card_le_univ (sites x)
  have cost (s : Finset (Bool × Bool)) : ∑ _r ∈ s, 30720*B ≤ 122880*B := by
    have h : (s.card : ℝ) ≤ 4 := by exact_mod_cast (show s.card ≤ 4 by simpa using card_le_univ s)
    rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 30720*B)).trans_eq (by ring)
  refine HasWitness.glue L T (fun _ => 30720*B) ?_ ?_ (fun _ _ => cost _) (fun _ _ => cost _)
  · rintro ⟨p,q⟩
    by_cases same : p = q
    · subst p
      cases q
      · apply pull_invert
        apply half
        · rintro _ ⟨x,⟨_,hx⟩,rfl⟩
          simp [low] at hx
          rw [invert_card]; omega
        · rintro _ ⟨y,⟨_,hy⟩,rfl⟩
          simp [low] at hy
          rw [invert_card]; omega
        · rintro _ ⟨x,⟨ha,hx⟩,rfl⟩ _ ⟨y,⟨hc,hy⟩,rfl⟩
          obtain ⟨ne,h⟩ := price x ha y hc
          simp [low] at hx hy
          have := bound x
          have := bound y
          rw [invert_card, invert_card]
          refine ⟨by omega, ?_⟩
          rw [show max (N - (sites x).card) (N - (sites y).card) =
            min (max (sites x).card (sites y).card) (N-min (sites x).card (sites y).card) by omega,
            show Nat.dist (N - (sites x).card) (N - (sites y).card) =
              Nat.dist (sites x).card (sites y).card by unfold Nat.dist; omega]
          exact h
      · apply half
        · exact fun _ hx => of_decide_eq_true hx.2
        · exact fun _ hy => of_decide_eq_true hy.2
        · rintro x ⟨ha,hx⟩ y ⟨hc,hy⟩
          simp [low] at hx hy
          obtain ⟨ne,h⟩ := price x ha y hc
          rw [min_eq_left (show max (sites x).card (sites y).card ≤
            N - min (sites x).card (sites y).card by omega)] at h
          exact ⟨ne,h⟩
    · rw [show 30720*B = 24*(1280*B) by ring]
      refine HasWitness.rectangle pos (by positivity) N
        (fun x _ => by have := bound x; omega) (fun y _ => by have := bound y; omega) ?_
      rintro x ⟨ha,hx⟩ y ⟨hc,hy⟩
      obtain ⟨ne,h⟩ := price x ha y hc
      have diff : low x ≠ low y := fun e => same (hx.symm.trans (e.trans hy))
      have large : N ≤ 2 * min (max (sites x).card (sites y).card)
          (N-min (sites x).card (sites y).card) := by
        by_cases h₁ : 2*(sites x).card ≤ N <;> by_cases h₂ : 2*(sites y).card ≤ N <;>
          simp [low, h₁, h₂] at diff <;> omega
      refine ⟨ne, ?_⟩
      have full : gauge v N = ∑ i, v i := by
        have no (i : Fin N) : ¬ N ≤ i.val := not_le.mpr i.isLt
        simp [gauge, no]
      rw [full]
      refine (sum_le_two_mul_gauge pos large).trans ?_
      have hn : 0 ≤ (Nat.dist (sites x).card (sites y).card : ℝ)*B := by positivity
      linarith
  · intro x ha y hc
    exact ⟨(low x, low y), ⟨⟨ha,rfl⟩,⟨hc,rfl⟩⟩, fun _ h => Prod.ext h.1.2.symm h.2.2.symm⟩

#check both_halves
#print axioms both_halves
end PartialComposition.Weighted
