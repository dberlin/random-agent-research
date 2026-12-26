module

public import Mathlib

@[expose] public section

namespace VectorScores

open Finset

abbrev BitWord (ℓ : ℕ) := Fin ℓ → Bool

variable {ℓ q r : ℕ}

/-- Translation on the Boolean cube by coordinatewise XOR. -/
def wordXor (x y : BitWord ℓ) : BitWord ℓ := fun k => x k ^^ y k

theorem wordXor_involutive (x : BitWord ℓ) : Function.Involutive (wordXor x) := by
  intro y
  funext k
  simp [wordXor]

theorem hammingDist_wordXor_zero (x y : BitWord ℓ) :
    hammingDist (wordXor x y) (fun _ => false) = hammingDist x y := by
  unfold hammingDist
  congr 1
  ext k
  cases hx : x k <;> cases hy : y k <;> simp [wordXor, hx, hy]

/-- Closed Hamming ball, including its boundary. -/
def hammingBall (c : BitWord ℓ) (r : ℕ) : Finset (BitWord ℓ) :=
  univ.filter fun z => hammingDist z c ≤ r

@[simp] theorem mem_hammingBall {c z : BitWord ℓ} :
    z ∈ hammingBall c r ↔ hammingDist z c ≤ r := by
  simp [hammingBall]

def hammingVolume (ℓ r : ℕ) : ℕ := (hammingBall (ℓ := ℓ) (fun _ => false) r).card

theorem card_hammingBall (c : BitWord ℓ) (r : ℕ) :
    (hammingBall c r).card = hammingVolume ℓ r := by
  refine card_equiv (wordXor_involutive c).toPerm ?_
  intro z
  change z ∈ hammingBall c r ↔ wordXor c z ∈ hammingBall (fun _ => false) r
  rw [mem_hammingBall, mem_hammingBall, hammingDist_wordXor_zero, hammingDist_comm]

theorem disjoint_hammingBall {a b : BitWord ℓ} (h : 2 * r < hammingDist a b) :
    Disjoint (hammingBall a r) (hammingBall b r) := by
  refine disjoint_left.mpr fun z ha hb => h.not_ge ?_
  rw [two_mul]
  exact (hammingDist_triangle_left a b z).trans
    (Nat.add_le_add (mem_hammingBall.mp ha) (mem_hammingBall.mp hb))

/-- At most `q` forbidden balls of radius `2 * r` cannot cover the cube.
Adding a point outside them preserves strict separation. -/
theorem exists_hamming_packing (h : q * hammingVolume ℓ (2 * r) < 2 ^ ℓ) :
    ∃ C : Fin (q + 1) → BitWord ℓ,
      (∀ i j, i ≠ j → 2 * r < hammingDist (C i) (C j)) ∧
      (∀ i j, i ≠ j → Disjoint (hammingBall (C i) r) (hammingBall (C j) r)) := by
  suffices ∃ C : Fin (q + 1) → BitWord ℓ, ∀ i j, i ≠ j → 2 * r < hammingDist (C i) (C j) by
    obtain ⟨C, hC⟩ := this
    exact ⟨C, hC, fun i j hij => disjoint_hammingBall (hC i j hij)⟩
  induction q with
  | zero => exact ⟨fun _ _ => false, fun i j hij => (hij (by omega)).elim⟩
  | succ q ih =>
    obtain ⟨C, hC⟩ := ih (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ q)) h)
    let S := univ.biUnion fun i => hammingBall (C i) (2 * r)
    have hS : S.card < (univ : Finset (BitWord ℓ)).card := by
      calc
        S.card ≤ ∑ i, (hammingBall (C i) (2 * r)).card := card_biUnion_le
        _ = (q + 1) * hammingVolume ℓ (2 * r) := by simp [card_hammingBall]
        _ < 2 ^ ℓ := h
        _ = _ := by simp [BitWord]
    obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card hS
    have hnew (i) : 2 * r < hammingDist z (C i) := by
      exact lt_of_not_ge fun hi => hz (mem_biUnion.mpr ⟨i, mem_univ _, mem_hammingBall.mpr hi⟩)
    refine ⟨Fin.cons z C, ?_⟩
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · simpa only [Fin.cons_zero, Fin.cons_succ] using hnew _
    · rw [Fin.cons_succ, Fin.cons_zero, hammingDist_comm]
      exact hnew _
    · rw [Fin.cons_succ, Fin.cons_succ]
      exact hC _ _ fun e => hij (congrArg Fin.succ e)

/-- Mode `c` of the restricted target, encoded over the binary field. -/
def ballMode (r : ℕ) (c x y : BitWord ℓ) : ZMod 2 :=
  if hammingDist (wordXor x y) c ≤ r then 1 else 0

theorem ballMode_eq_weight (r : ℕ) (c x y : BitWord ℓ) :
    ballMode r c x y =
      if hammingDist (wordXor (wordXor x y) c) (fun _ => false) ≤ r then 1 else 0 := by
  rw [hammingDist_wordXor_zero, ballMode]

/-- Subtraction of these binary entries is precisely Boolean XOR. -/
theorem ballMode_sub_eq_xor (r : ℕ) (a b x y : BitWord ℓ) :
    ballMode r a x y - ballMode r b x y =
      if decide (hammingDist (wordXor x y) a ≤ r) ^^ decide (hammingDist (wordXor x y) b ≤ r)
      then 1 else 0 := by
  unfold ballMode
  by_cases ha : hammingDist (wordXor x y) a ≤ r <;>
    by_cases hb : hammingDist (wordXor x y) b ≤ r <;> simp [ha, hb]

/-- A hit of the first mode survives subtraction when the balls are disjoint. -/
theorem ballMode_sub_ne_zero {a b x y : BitWord ℓ}
    (hd : Disjoint (hammingBall a r) (hammingBall b r))
    (ha : hammingDist (wordXor x y) a ≤ r) : ballMode r a x y - ballMode r b x y ≠ 0 := by
  have hb : ¬ hammingDist (wordXor x y) b ≤ r := fun h =>
    disjoint_left.mp hd (mem_hammingBall.mpr ha) (mem_hammingBall.mpr h)
  simp [ballMode, ha, hb]

/-- Each row translates into the union of two balls. This support bound
holds for arbitrary centers, even before imposing separation. -/
theorem xor_row_support_le (r : ℕ) (a b x : BitWord ℓ) :
    (univ.filter fun y => ballMode r a x y - ballMode r b x y ≠ 0).card ≤
      2 * hammingVolume ℓ r := by
  calc
    _ ≤ (hammingBall a r ∪ hammingBall b r).card := by
      refine card_le_card_of_injOn (wordXor x) ?_ (wordXor_involutive x).injective.injOn
      intro y hy
      have hn := (mem_filter.mp hy).2
      change wordXor x y ∈ hammingBall a r ∪ hammingBall b r
      rw [mem_union, mem_hammingBall, mem_hammingBall]
      by_contra! h
      exact hn (by simp [ballMode, h.1.not_ge, h.2.not_ge])
    _ ≤ (hammingBall a r).card + (hammingBall b r).card := card_union_le _ _
    _ = _ := by rw [card_hammingBall, card_hammingBall, two_mul]

end VectorScores
