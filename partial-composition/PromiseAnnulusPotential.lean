module

public import PromiseAnnulusFejer
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

open Real

lemma bump_size {v : ℕ} (p : 0 < v) (x : ℝ) : |bump v x| ≤ (v:ℝ)*|x| := by
  rw [bump,abs_mul,abs_of_nonneg (by unfold fejer; positivity : 0 ≤ fejer v x)]
  apply (mul_le_of_le_one_right (abs_nonneg _) (fejer_unit p x)).trans
  simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) v)] using Real.abs_sin_le_abs (x:=(v:ℝ)*x)

lemma bump_far {v : ℕ} (p : 0 < v) {x : ℝ} (small : |x| ≤ π) :
    |bump v x| * ((v:ℝ)*|x|) ≤ π^2 := by
  rw [bump,abs_mul,abs_of_nonneg (by unfold fejer; positivity : 0 ≤ fejer v x)]
  have h : |Real.sin (v*x)| ≤ (v:ℝ)*|x| := by
    simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) v)] using Real.abs_sin_le_abs (x:=(v:ℝ)*x)
  have vp : (0:ℝ)<v := by positivity
  calc
    _ ≤ ((v:ℝ)*|x|) * fejer v x * ((v:ℝ)*|x|) := by
      unfold fejer
      gcongr
    _ = (‖dir v x‖ * |x|)^2 := by unfold fejer; field_simp
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (dir_bound v small) _

/-- Telescope the two regimes with a single potential; no threshold index. -/
lemma potential {a u : ℝ} (pos : 0 ≤ u) (n : 0 ≤ a) (head : a ≤ u) (tail : a*u ≤ π^2) :
    a ≤ 32/(1+u) - 32/(1+2*u) := by
  suffices a*((1+u)*(1+2*u)) ≤ 32*u by
    field_simp
    linarith only [this]
  rcases le_total u (16/5) with l|l
  · have bd : (1+u)*(1+2*u) ≤ 32 := by
      apply le_trans (b := (1+16/5:ℝ)*(1+2*(16/5))) _ (by norm_num)
      gcongr
    exact (mul_le_mul_of_nonneg_left bd n).trans
      ((mul_le_mul_of_nonneg_right head (by norm_num : (0:ℝ) ≤ 32)).trans_eq (mul_comm _ _))
  have p : π ≤ 16/5 := by linarith only [Real.pi_lt_d2]
  have sq := pow_le_pow_left₀ Real.pi_pos.le p 2
  have t : 0 < u := by linarith
  apply le_of_mul_le_mul_right _ t
  calc
    _ = (a*u)*((1+u)*(1+2*u)) := by ring
    _ ≤ (16/5:ℝ)^2 * ((21/16*u)*(37/16*u)) := by
      exact mul_le_mul (tail.trans sq) (mul_le_mul (by linarith) (by linarith)
        (by positivity) (by positivity)) (by positivity) (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg u]

lemma bump_sum (G : ℕ) {x : ℝ} (small : |x| ≤ π) :
    ∑ i : Fin G, |bump (2^i.val) x| ≤ 32 := by
  let f (i : ℕ) := 32/(1+2^i*|x|)
  have h (i : ℕ) : |bump (2^i) x| ≤ f i - f (i+1) := by
    have t := potential (by positivity) (abs_nonneg _) (bump_size (v:=2^i) (by positivity) x)
      (bump_far (by positivity) small)
    push_cast at t
    rw [show f (i+1) = 32/(1+2*(2^i*|x|)) by unfold f; rw [pow_succ']; ring]
    exact t
  rw [Fin.sum_univ_eq_sum_range (fun i => |bump (2^i) x|)]
  apply (sum_le_sum fun i _ => h i).trans
  rw [Finset.sum_range_sub' f]
  apply (sub_le_self _ (by unfold f; positivity)).trans
  unfold f
  exact div_le_self (by norm_num) (le_add_of_nonneg_right (by positivity))

end PartialComposition.PromiseGuard.Annulus
