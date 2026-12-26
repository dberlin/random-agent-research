module

public import ParityFiber
public import CollisionRect
public import SupportRank
public import IndependentCount
public import SharedScores
public import VectorPacking

@[expose] public section

namespace VectorScores.Circuit

open scoped Classical

variable {X Y J I D U : Type*}

/-- Select some assignments to the third word, without changing either set of weights. -/
def selectModes (N : Circuit X Y J I D) (f : U → J) : Circuit X Y U I D where
  raw i := ⟨(N.raw i).row, (N.raw i).col, (N.raw i).mode ∘ f⟩
  test := N.test
  parityWeight := N.parityWeight
  scoreWeight := N.scoreWeight
  paritySkip := ⟨N.paritySkip.row, N.paritySkip.col, N.paritySkip.mode ∘ f⟩
  scoreSkip := ⟨N.scoreSkip.row, N.scoreSkip.col, N.scoreSkip.mode ∘ f⟩

variable [Fintype I]

private theorem select_score (N : Circuit X Y J I D) (f : U → J) (u : U) (x : X) (y : Y) :
    (N.selectModes f).score u x y = N.score (f u) x y := rfl

private theorem select_output (N : Circuit X Y J I D) (f : U → J)
    (table : (D → ZMod 3) → ZMod 2 → ZMod 2) (u : U) (x : X) (y : Y) :
    (N.selectModes f).output table u x y = N.output table (f u) x y := rfl

private theorem select_odd (N : Circuit X Y J I D) (f : U → J) :
    (N.selectModes f).odd = N.odd := rfl

private theorem rectangle_sides {a b n q : ℕ} (hn : 0 < n) (ha : a ≤ n) (hb : b ≤ n)
    (hab : n * n ≤ q * a * b) : n ≤ q * a ∧ n ≤ q * b := by
  constructor
  · exact Nat.le_of_mul_le_mul_right (hab.trans (Nat.mul_le_mul_left _ hb)) hn
  · rw [mul_right_comm q a b] at hab
    exact Nat.le_of_mul_le_mul_right (hab.trans (Nat.mul_le_mul_left _ ha)) hn

variable {ℓ r m : ℕ} [Fintype D]

/-- The finite gate inequality after separation. We require the volume test for a
packing, and a hit on each sufficiently large rectangle, not a rank bound or
a choice of modes. Only columns encountered by the circuit must be nonconstant. -/
theorem separated_ball_bound (N : Circuit (BitWord ℓ) (BitWord ℓ) (BitWord ℓ) I D)
    (table : (D → ZMod 3) → ZMod 2 → ZMod 2) (offset : ZMod 2)
    (hnc : ∀ z x y, table (N.score z x y) 0 ≠ table (N.score z x y) 1)
    (hex : ∀ z x y, N.output table z x y = offset + ballMode r z x y)
    (hpack : 3 ^ Fintype.card D * hammingVolume ℓ (2 * r) < 2 ^ ℓ)
    (hsize : (3 ^ Fintype.card D) ^ 3 * m ≤ 2 ^ ℓ)
    (hhit : ∀ (z : BitWord ℓ) (A B : Finset (BitWord ℓ)), m ≤ A.card → m ≤ B.card →
      ∃ x ∈ A, ∃ y ∈ B, hammingDist (wordXor x y) z ≤ r) :
    2 ^ ℓ < (3 ^ Fintype.card D) ^ 3 * (m + 2 * hammingVolume ℓ r * (2 * N.odd.card + 1)) := by
  obtain ⟨C, _, hdisj⟩ := exists_hamming_packing hpack
  obtain ⟨i, j, A, B, hij, hab, _, hrank⟩ :=
    (N.selectModes C).collision_rectangle_rank (Fintype.card_fin _) table
  let M : Matrix (BitWord ℓ) (BitWord ℓ) (ZMod 2) :=
    Matrix.of fun x y => ballMode r (C i) x y - ballMode r (C j) x y
  have low : (Matrix.of fun (x : A) (y : B) => M x y).rank ≤ 2 * N.odd.card + 1 := by
    simp only [select_score, select_output, select_odd, hex, add_sub_add_left_eq_sub] at hrank
    exact hrank (fun x y => hnc (C i) x y)
  let q := (3 ^ Fintype.card D) ^ 3
  have hp : 0 < q := by unfold q; positivity
  have hcard : Fintype.card (BitWord ℓ) = 2 ^ ℓ := by simp [BitWord]
  rw [hcard] at hab
  have ha : A.card ≤ 2 ^ ℓ := A.card_le_univ.trans_eq hcard
  have hb : B.card ≤ 2 ^ ℓ := B.card_le_univ.trans_eq hcard
  obtain ⟨sideA, sideB⟩ := rectangle_sides (by positivity : 0 < 2 ^ ℓ) ha hb hab
  have hA : m ≤ A.card := Nat.le_of_mul_le_mul_left (hsize.trans sideA) hp
  have bound := dense_rectangle_rank M (r := m) (c := m) (D := 2 * hammingVolume ℓ r)
    (by
      intro x
      refine le_trans (Finset.card_le_card ?_) (xor_row_support_le r (C i) (C j) x)
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy) (by
      intro R S hR hS
      obtain ⟨x, hx, y, hy, hxy⟩ := hhit (C i) R S hR hS
      exact ⟨x, hx, y, hy, ballMode_sub_ne_zero (hdisj i j hij) hxy⟩) A B hA
  exact lt_of_le_of_lt sideB (Nat.mul_lt_mul_of_pos_left
    (lt_of_lt_of_le bound (Nat.add_le_add (Nat.le_refl m) (Nat.mul_le_mul_left _ low))) hp)

end VectorScores.Circuit
