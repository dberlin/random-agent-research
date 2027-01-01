module

public import PromiseAnnulusTangent
public import PromiseAnnulusTail

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

variable {G n L : ℕ} {a : ℝ}

def profile (w : Fin G → ℕ) (L d : ℕ) (t : Fin G → ℝ) := 1 - multiplier L (centre w d t)

def totalError (G d L : ℕ) (a : ℝ) := 3*localError G d a + 16/(L*a)

lemma grid_estimate (p : 0 < L) (ha : 0 < a) (wide : 6*L ≤ n+n+1)
    (f : ℝ → ℂ) (norm : ∀ x, ‖f x‖ = 1) (z : f 0 = 1) {k : ℤ} (safe : |k|+4*(L:ℤ) ≤ n+n+1)
    {e : ℝ} (en : 0 ≤ e) (near : ∀ x : ℝ, |x| ≤ a → ‖f x - wave k x‖ ≤ e) :
    ‖(∑ s, weights (n+n+1) L s * f (pointAngle (n+n+1) s)) - ((1-multiplier L k:ℝ):ℂ)‖ ≤
      3*e+16/(L*a) := by
  let N := n+n+1
  have localCost (j) : ‖window N L j * (f (angle N j) - wave k (angle N j))‖ ≤
      ‖window N L j‖*e + farMass N L a j*2 := by
    rw [norm_mul,farMass]
    split
    · have le : ‖f (angle N j) - wave k (angle N j)‖ ≤ 2 :=
        (norm_sub_le ..).trans (by rw [norm,norm_wave]; norm_num)
      exact (mul_le_mul_of_nonneg_left le (norm_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
    rename_i h
    rw [zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left (near _ (le_of_not_gt h)) (norm_nonneg _)
  have freq : |k|+4*(L:ℤ) ≤ (N:ℤ) := by unfold N; push_cast; exact safe
  rw [mesh_eval,z,Complex.ofReal_sub,Complex.ofReal_one,← window_sample (N:=N) (by unfold N; omega) freq,
    sub_sub_sub_cancel_left,norm_sub_rev,← sum_sub_distrib]
  change ‖∑ j ∈ Finset.range N,
    (window N L j * f (angle N j) - window N L j * wave k (angle N j))‖ ≤ _
  simp only [← mul_sub]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum fun j _ => localCost j).trans
  rw [sum_add_distrib,← sum_mul,← sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (window_mass p wide) en)
    ((mul_le_mul_of_nonneg_right (grid_tail p ha n) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

/-- Grid chosen after the frequencies, uniformly in the argument t. -/
theorem quadrature (w : Fin G → ℕ) (wp : ∀ i, 1 ≤ w i) (d : ℕ) (p : 0 < L) (ha : 0 < a) :
    ∃ N, Nonempty (Quadrature (Option (Fin N)) dyadic w L d (profile w L d) (totalError G d L a)) := by
  let n := d*G*2^G+1+6*L
  let N := n+n+1
  have wide : 6*L ≤ N := by unfold N n; omega
  refine ⟨N,⟨⟨weights N L,fun s => path w d (pointAngle N s),weights_total p wide,?_,
    path_moment w d p wide,?_,?_⟩⟩⟩
  · intro s
    apply path_budget _ wp
    cases s with
    | none => simpa [pointAngle] using Real.pi_pos.le
    | some j => exact angle_cap (by unfold N; omega) j.isLt
  · unfold totalError localError
    positivity
  intro t unit
  obtain ⟨lo,hi⟩ := multiplier_range p (centre w d t)
  refine ⟨sub_nonneg.mpr hi,sub_le_self _ lo,?_⟩
  have safe : |centre w d t|+4*(L:ℤ) ≤ (n:ℤ)+n+1 := by
    have h := centre_bound w wp d t unit
    unfold n
    omega
  exact grid_estimate p ha wide (fun x => phase (path w d x) t) (fun _ => norm_phase _)
    (by simp [phase]) safe (by unfold localError; positivity)
    (fun _ h => (phase_distance ..).trans (path_tangent w wp d t unit h))

end PartialComposition.PromiseGuard.Annulus
