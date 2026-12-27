module

public import Theorem1

@[expose] public section

namespace VectorScores

private theorem half_density_hit {s r u : ℕ} (hs : 128 * s ≤ r) (hr : 400 ≤ r)
    (hu : 2 ^ (16 * r) ≤ 2 * (3 ^ s) ^ 3 * u) :
    (2 : ℝ) ^ (16 * r) * Real.exp (-((16 * r : ℕ) : ℝ) / 512) < u := by
  have hu' : (2 : ℝ) ^ (16 * r) ≤ 2 * (3 ^ s) ^ 3 * u := by exact_mod_cast hu
  have hpos : (0 : ℝ) < u := by
    have : 0 < u := Nat.pos_of_ne_zero fun h => by simp [h] at hu
    exact_mod_cast this
  have he : Real.exp (-((16 * r : ℕ) : ℝ) / 512) = (Real.exp ((r : ℝ) / 32))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; push_cast; ring
  rw [he, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  have eq27 : ((3 : ℝ) ^ s) ^ 3 = 27 ^ s := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [eq27] at hu'
  exact lt_of_le_of_lt (hu'.trans (by nlinarith [show 0 ≤ (27 : ℝ) ^ s * u by positivity]))
    (mul_lt_mul_of_pos_left (exp_bound hs hr) hpos)

/-- Lemma 6. Here `r = d*k`, `n = 4^k` and `q = 3^s`. The square root of
`2^(21*r)` is exactly `n^(21*d/4)`; the bound does not depend on a circuit or on
a choice of packing. -/
theorem rectangle_rank {s r : ℕ} (hs : 128 * s ≤ r) (hr : 400 ≤ r)
    (a b : BitWord (16 * r)) (hab : 2 * r < hammingDist a b)
    (A B : Finset (BitWord (16 * r)))
    (hA : 2 ^ (16 * r) ≤ (3 ^ s) ^ 3 * A.card)
    (hB : 2 ^ (16 * r) ≤ (3 ^ s) ^ 3 * B.card) :
    Real.sqrt (2 ^ (21 * r)) / (4 * (3 ^ s) ^ 3) ≤
      (Matrix.of fun (x : A) (y : B) => ballMode r a x y - ballMode r b x y).rank := by
  classical
  let q := (3 ^ s) ^ 3
  let u := min A.card ((B.card + 1) / 2)
  have hu : 2 ^ (16 * r) ≤ 2 * q * u := by
    unfold u
    rw [show 2 * q = q * 2 by ring, mul_assoc]
    rcases le_total A.card ((B.card + 1) / 2) with h | h
    · rw [min_eq_left h]
      exact hA.trans (Nat.mul_le_mul_left q (by omega))
    · rw [min_eq_right h]
      exact hB.trans (Nat.mul_le_mul_left q (by omega))
  let M := Matrix.of fun x y => ballMode r a x y - ballMode r b x y
  let R := (Matrix.of fun (x : A) (y : B) => M x y).rank
  let V := hammingVolume (16 * r) r
  have h : B.card < u + 2 * V * R := by
    refine dense_rectangle_rank M (r := u) (c := u) ?_ ?_ A B (min_le_left _ _)
    · intro x
      refine le_trans (Finset.card_le_card ?_) (xor_row_support_le r a b x)
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy
    · intro X Y hX hY
      obtain ⟨x, hx, y, hy, hit⟩ := ball_hit rfl (half_density_hit hs hr hu) a X Y hX hY
      exact ⟨x, hx, y, hy, ballMode_sub_ne_zero (disjoint_hammingBall hab) hit⟩
  have h1 : B.card ≤ 2 * (2 * V * R) := by unfold u at h; omega
  have h2 : 2 ^ (16 * r) ≤ V * (4 * q * R) := by
    calc _ ≤ q * B.card := hB
      _ ≤ q * (2 * (2 * V * R)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have h3 : 2 ^ (21 * r) ≤ (4 * q * R) ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ (11 * r))
    calc 2 ^ (11 * r) * 2 ^ (21 * r) = (2 ^ (16 * r)) ^ 2 := by
            rw [← pow_add, ← pow_mul]; congr 1; omega
      _ ≤ (V * (4 * q * R)) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = V ^ 2 * (4 * q * R) ^ 2 := by rw [mul_pow]
      _ ≤ _ := Nat.mul_le_mul_right _ (hammingVolume_sixteenth r)
  change Real.sqrt (2 ^ (21 * r)) / (4 * (3 ^ s) ^ 3) ≤ (R : ℝ)
  rw [div_le_iff₀ (by positivity), mul_comm (R : ℝ), Real.sqrt_le_iff]
  exact ⟨by positivity, by unfold q at h3; exact_mod_cast h3⟩

end VectorScores
