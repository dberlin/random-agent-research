module
public import ParityStage

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset
open scoped Classical
noncomputable section

private theorem incidence_sum {X J : Type} [Fintype J] [DecidableEq J] (S : Finset X) (A : X → Finset J)
    (f : X → ℝ) :
    (∑ j : J, ∑ x ∈ S.filter (fun x => j ∈ A x), f x) =
      ∑ x ∈ S, ((A x).card : ℝ) * f x := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter]
  simp

private theorem positive_term {X : Type} {S : Finset X} {f : X → ℝ}
    (h : 0 < ∑ x ∈ S, f x) : ∃ x ∈ S, 0 < f x := by
  by_contra! hn
  exact h.not_ge (sum_nonpos hn)

private theorem weight_gap {w k : ℕ} (even : 2 ∣ k) (gap : 2*w < k ∨ 8*k ≤ 11*w) :
    (8*(k:ℝ)/11) * (w - ((k:ℝ)/2-1)) ≤ (w:ℝ) * (w - ((k:ℝ)/2-1)) := by
  rcases gap with low | high
  · have h : 2*(w:ℝ)+2 ≤ k := by exact_mod_cast (show 2*w+2 ≤ k by omega)
    exact mul_le_mul_of_nonpos_right (by linarith [Nat.cast_nonneg (α := ℝ) w]) (by linarith)
  · have h : 8*(k:ℝ) ≤ 11*(w:ℝ) := by exact_mod_cast high
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])

theorem boost_weight {X J : Type} [Fintype J] [DecidableEq J] (S : Finset X) (A : X → Finset J)
    (k : ℕ) (hk : Fintype.card J = k) (hS : S.Nonempty) (big : 128 ≤ k)
    (bad : ∀ x ∈ S, 2*(A x).card < k ∨ 8*k ≤ 11*(A x).card)
    (a : ℝ) (ha : 0 < a)
    (mean : (S.card:ℝ)*((k:ℝ)/2-1+a) ≤ ∑ x ∈ S, ((A x).card:ℝ))
    (even : 2 ∣ k)
    (upper : (∑ x ∈ S, ((A x).card:ℝ)) ≤ (S.card:ℝ)*((2:ℝ)*k/3)) :
    ∃ j : J, let T := S.filter fun x => j ∈ A x
             T.Nonempty ∧ (T.card:ℝ)*((k:ℝ)/2-1+(1+1/16:ℝ)*a) ≤ ∑ x ∈ T, ((A x).card:ℝ) := by
  let W (x : X) := ((A x).card : ℝ)
  let b := (k:ℝ)/2-1
  let r := (1+1/16:ℝ)*a
  have kp : (0:ℝ) < k := by
    rw [← hk]
    exact_mod_cast (show 0 < Fintype.card J by omega)
  have sp : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  have excess : (S.card:ℝ)*a ≤ ∑ x ∈ S, (W x - b) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    dsimp [W, b]
    linarith only [mean]
  have gain : (∑ x ∈ S, W x * r) < ∑ x ∈ S, W x * (W x - b) := by
    calc
      (∑ x ∈ S, W x * r) = (∑ x ∈ S, W x) * r := (sum_mul ..).symm
      _ ≤ (S.card:ℝ)*(2*k/3:ℝ)*r := mul_le_mul_of_nonneg_right upper (by unfold r; positivity)
      _ < (8*(k:ℝ)/11) * ((S.card:ℝ)*a) := by
        unfold r
        linarith only [mul_pos (mul_pos sp kp) ha]
      _ ≤ (8*(k:ℝ)/11) * ∑ x ∈ S, (W x - b) := mul_le_mul_of_nonneg_left excess (by positivity)
      _ ≤ ∑ x ∈ S, W x * (W x - b) := by
        rw [mul_sum]
        exact sum_le_sum fun x hx => weight_gap even (bad x hx)
  have total : 0 < ∑ j : J, ∑ x ∈ S.filter (fun x => j ∈ A x), (W x - (b+r)) := by
    rw [incidence_sum]
    simp only [← sub_sub, mul_sub, sum_sub_distrib] at gain ⊢
    exact sub_pos.mpr gain
  obtain ⟨j, _, hj⟩ := positive_term total
  refine ⟨j, ?_, ?_⟩
  · obtain ⟨x, hx, _⟩ := positive_term hj
    exact ⟨x, hx⟩
  · rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hj
    exact (sub_pos.mp hj).le

#check boost_weight
#print axioms boost_weight
end
end PartialComposition.Secret.Linear.ParityPrice
