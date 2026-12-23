import FlatLoss
import Strong

namespace AffineCoverRank.Flats
open Finset Real
noncomputable section
variable {n u : ℕ}

theorem cell_gain (C : Finset (Cube n)) (V : Space n) (y : Cube u → Cube n)
    (part : ∀ x ∈ C, ∃! j, x + y j ∈ V) (hc : 0 < (C.card : ℝ)) (B : Finset (Cube u))
    (bad : ∀ j ∈ B, (2:ℝ)^u * (cell C V (y j)).card ≤ C.card / (2:ℝ)) :
    (C.card : ℝ) * B.card / (5 * (2:ℝ)^u) ≤
      bits C V + (C.card : ℝ) * u - C.card * logb 2 C.card := by
  classical
  have partition (f : Cube n → ℝ) :
      (∑ j, ∑ x ∈ cell C V (y j), f x) = ∑ x ∈ C, f x := by
    simp only [cell, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨j,hj,hu⟩ := part x hx
    rw [sum_eq_single_of_mem j (mem_univ _) (fun k _ hk => ite_eq_right (mt (hu k) hk)),
      ite_eq_left hj]
  have mass : (∑ j, ((cell C V (y j)).card : ℝ)) = C.card := by
    simpa using partition (fun _ => 1)
  have q : (Fintype.card (Cube u) : ℝ) = 2^u := by
    simp [Cube, ZMod.card]
  let p (j : Cube u) := ((cell C V (y j)).card : ℝ) / C.card
  have kl := kl_bad_atoms_bits p (fun j => by unfold p; positivity)
    (by unfold p; rw [← sum_div, mass, div_self hc.ne']) B (by
      intro j hj
      unfold p
      rw [q, ← mul_div_assoc, div_le_iff₀ hc]
      linarith only [bad j hj])
  rw [q] at kl
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left kl hc.le).trans_eq ?_
  rw [mul_sum]
  let f (x : Cube n) := logb 2 (cell C V x).card + u - logb 2 C.card
  calc
    _ = ∑ j, ∑ x ∈ cell C V (y j), f x := by
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, show (C.card : ℝ) * p j = (cell C V (y j)).card from
        mul_div_cancel₀ _ hc.ne', ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun x hx => ?_
      unfold p f
      rw [← cell_eq C (mem_cell.mp hx).2]
      have hp := cell_pos V (mem_cell.mp hx).1
      rw [logb_mul (by positivity) (div_pos hp hc).ne', logb_div hp.ne' hc.ne',
        logb_pow, logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
      ring
    _ = _ := by
      rw [partition]
      simp only [f, bits, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]

end
end AffineCoverRank.Flats
