module

public import MonomialCoverSharp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover.Example
open Classical Finset

variable {J F : Type} [Field F] [Fintype J] {t p : ℕ}

/-- For bounded slack the stronger obstruction suffices: the remaining list
cannot realize the tensor even if every factor may change. -/
def ContainsStrict (q e : ℕ) (W : Submodule F (J × Label 3 t p → F)) : Prop :=
  ∀ (j : J) (l : ℕ) (P : Fin l → Pattern (Option (Fin 3)))
    (a : J × Label 3 t p → F) (b T : Point J 3 t p → F),
    l + 1 < q → l + 1 ≤ rank available (data F (le_refl 3) t p j) + e →
    (∀ i, P i ∈ ordinary _) → Rectangular.Realizes T P →
    (∀ x y, (∀ i, i ≠ none → x i = y i) → b x = b y) →
    (∀ x, data F (le_refl 3) t p j x = T x + a (output x) * b x) →
    ¬ Rectangular.Realizes (data F (le_refl 3) t p j) P → a ∈ W

/-- The same constant as in `SlackExample.sharp`, also for e = 0, 1, 2.
The cutoff is strict even when no extra term is permitted. -/
theorem bounded_slack (F J : Type) [Field F] [Fintype J] (q e : ℕ)
    (hq : 5 ≤ q) (he : e < 3) :
    ∃ t p : ℕ,
      (∀ j : J, rank available (data F (le_refl 3) t p j) = q-1) ∧
      (∀ S : ∀ i, Finset (Alphabet J 3 t p i),
        (∀ j, min q (rank available (Rect.keep S (data F (le_refl 3) t p j))) =
          min q (rank available (data F (le_refl 3) t p j))) →
        Fintype.card J*q^3*(Nat.sqrt (1 + min e q) + 1) ≤ 80000 * (S none).card) ∧
      (∀ W : Submodule F (J × Label 3 t p → F), ContainsStrict q e W →
        Fintype.card J*q^3*(Nat.sqrt (1 + min e q) + 1) ≤ 80000 * Module.finrank F W) := by
  obtain ⟨t,p,ht,cost,_,boxes,spaces⟩ := sharp F J (le_refl 3) (k := q-1) (by omega)
  have ranks (j : J) := (data_rank F (le_refl 3) ht p j).trans cost
  have scale (b : ℕ) (h : Fintype.card J * (q-1)^3 ≤ (4*3)^3 * b) :
      Fintype.card J*q^3*(Nat.sqrt (1 + min e q) + 1) ≤ 80000 * b := by
    have root : Nat.sqrt (1 + min e q) + 1 ≤ 2 := by
      have hh := Nat.sqrt_le (1 + min e q)
      by_contra! bad
      have hi := Nat.mul_le_mul (show 2 ≤ Nat.sqrt (1 + min e q) by omega)
        (show 2 ≤ Nat.sqrt (1 + min e q) by omega)
      omega
    calc
      _ ≤ Fintype.card J * (2*(q-1))^3 * 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)) root
      _ = 16 * (Fintype.card J * (q-1)^3) := by ring
      _ ≤ 80000 * b := by omega
  refine ⟨t,p,ranks,fun S h => scale _ (boxes q (by omega) S h),fun W h => scale _ (spaces W ?_)⟩
  intro j a b T dep eq len
  obtain ⟨P,ok,rep⟩ := ranked available T
  refine h j _ P a b T ?_ ?_ ok rep dep eq ?_
  · rw [len,ranks]; omega
  · omega
  · intro absorb
    have short := rank_le available ⟨P,ok,absorb⟩
    omega

#check bounded_slack
#print axioms bounded_slack
end SliceCore.Block.Rectangular.MonomialCover.Example
