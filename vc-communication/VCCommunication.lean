module

public import Transfer
public import Disjoint

@[expose] public section

namespace VC
noncomputable section
open Finset Real
variable {q δ K D : ℝ} {n k m : ℕ}

/-- Uniform correlation of a single deterministic strategy. The same bound
    applies to any convex combination by linearity. -/
theorem inner_product (h : Rates q δ K D) (hq : 1/2 ≤ q)
    (t : Tree (Cube n) (Cube n) K D m) :
    |rect univ univ (fun x y => ip n x y * t.eval x y)| ≤
    (1 + 8*K^δ)^m * √(Fintype.card (Cube n)) * cost q (univ : Finset (Cube n)) (univ : Finset (Cube n)) :=
  transfer h (signs_bound (ip_signs n) hq) (sqrt_nonneg _) t univ univ

private theorem legal_eq (x : Cube n) (y : Columns k n) (h : Apart x y) :
    tensor n legal x y = tensor n tile x y := by
  refine prod_congr rfl fun i _ => ?_
  cases e : y i with
  | none => simp [legal, tile, h i e]
  | some => rfl

private theorem illegal_eq (x : Cube n) (y : Columns k n) (h : ¬ Apart x y) :
    tensor n legal x y = 0 := by
  unfold Apart at h
  push Not at h
  obtain ⟨i,hi,hx⟩ := h
  exact prod_eq_zero (mem_univ i) (by simp [hi, legal, Bool.eq_true_of_not_eq_false hx])

/-- Exact nondeterministic cover. Each certificate has a separate adaptive tree.
    Soundness is on *all* inputs, overlap on positive inputs is unrestricted. -/
theorem disjointness {I : Type} [Fintype I] (h : Rates q δ K D) (hd : 2*δ ≤ 1)
    (hk : 4 ≤ (k:ℝ)) (hkd : 16 ≤ (k:ℝ)*δ)
    (t : I → Tree (Cube n) (Columns k n) K D m)
    (sound : ∀ x y, ¬ Apart x y → ∀ i, (t i).eval x y = 0)
    (cover : ∀ x y, Apart x y → 1 ≤ ∑ i, (t i).eval x y) :
    (2*((k:ℝ)+1))^n ≤ (Fintype.card I : ℝ) *
      ((1 + 8*K^δ)^m * √(base k δ ^ n) * cost q (univ : Finset (Cube n)) (univ : Finset (Columns k n))) := by
  have point (x : Cube n) (y : Columns k n) :
      tensor n legal x y ≤ ∑ i, tensor n tile x y * (t i).eval x y := by
    by_cases hx : Apart x y
    · have pos : 0 ≤ tensor n legal x y := by
        apply prod_nonneg
        intro i _
        cases y i <;> simp [legal]
        split <;> norm_num
      rw [← mul_sum, ← legal_eq x y hx]
      exact le_mul_of_one_le_right pos (cover x y hx)
    · simp [illegal_eq x y hx, sound x y hx]
  rw [← legal_mass]
  refine (sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => point x y).trans ?_
  rw [show (∑ x, ∑ y, ∑ i, tensor n tile x y * (t i).eval x y) =
      ∑ i, rect univ univ (fun x y => tensor n tile x y * (t i).eval x y) by
        unfold rect
        symm
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm]
  have hb := disj_bound n h.d0 h.total hd hk hkd
  exact (sum_le_sum (s := univ) fun i _ => (le_abs_self _).trans
    (transfer h hb (sqrt_nonneg _) (t i) univ univ)).trans_eq (by simp)

#print axioms inner_product
#print axioms disjointness
end
end VC
