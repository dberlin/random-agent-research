module

public import PromiseAnnulusPotential

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

variable {G L N : ℕ}

def dyadic (i : Fin G) : ℕ := 2^i.val

def path (w : Fin G → ℕ) (d : ℕ) (x : ℝ) (i : Fin G) : ℝ :=
  (d:ℝ)/(32*w i) * bump (dyadic i) x

@[simp] lemma path_zero (w : Fin G → ℕ) (d : ℕ) : path w d 0 = 0 := by
  funext i
  simp [path,bump]

lemma path_budget (w : Fin G → ℕ) (wp : ∀ i, 1 ≤ w i) (d : ℕ) {x : ℝ} (small : |x| ≤ Real.pi) :
    ∑ i, w i * |path w d x i| ≤ (d:ℝ) := by
  have e (i : Fin G) : (w i:ℝ)*|path w d x i| = (d:ℝ)/32 * |bump (dyadic i) x| := by
    have p : (0:ℝ)<w i := Nat.cast_pos.mpr (wp i)
    rw [path,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)/(32*w i))]
    field_simp
  simp_rw [e]
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (bump_sum G small) (by positivity : (0:ℝ) ≤ d/32)).trans_eq (by ring)

lemma path_band (w : Fin G → ℕ) (d : ℕ) (α : Fin G → ℕ) :
    Band (2 * ∑ i, dyadic i * α i) (fun x => ∏ i, (path w d x i:ℂ)^(α i)) := by
  rw [mul_sum]
  simp only [← Nat.mul_assoc]
  apply Band.prod univ (fun i => 2*dyadic i * α i) (fun i x => (path w d x i:ℂ)^α i)
  intro i
  apply Band.pow
  simp only [path,Complex.ofReal_mul]
  exact Band.scale _ (bump_band _)

/-- One atom at zero, and the negative rectangular window on a finite grid. -/
def weights (N L : ℕ) : Option (Fin N) → ℂ
  | none => 1
  | some j => -window N L j.val

def pointAngle (N : ℕ) : Option (Fin N) → ℝ
  | none => 0
  | some j => angle N j.val

lemma mesh_eval (N L : ℕ) (f : ℝ → ℂ) :
    ∑ s, weights N L s * f (pointAngle N s) =
      f 0 - ∑ j ∈ Finset.range N, window N L j * f (angle N j) := by
  rw [Fintype.sum_option,← Fin.sum_univ_eq_sum_range]
  simp only [weights,pointAngle,one_mul,neg_mul,sum_neg_distrib,sub_eq_add_neg]

lemma weights_total (p : 0 < L) (wide : 6*L ≤ N) : ∑ s, ‖weights N L s‖ ≤ 4 := by
  rw [Fintype.sum_option]
  simp only [weights,norm_neg,norm_one]
  rw [Fin.sum_univ_eq_sum_range (fun j => ‖window N L j‖)]
  linarith only [window_mass p wide]

lemma path_moment (w : Fin G → ℕ) (d : ℕ) (p : 0 < L) (wide : 6*L ≤ N)
    (α : Fin G → ℕ) (low : ∑ i, dyadic i * α i ≤ L) :
    ∑ s, weights N L s * ∏ i, (path w d (pointAngle N s) i:ℂ)^α i = 0 := by
  rw [mesh_eval N L (fun x => ∏ i, (path w d x i:ℂ)^α i),
    Band.reproduce p wide (path_band w d α) (Nat.mul_le_mul_left _ low),sub_self]

end PartialComposition.PromiseGuard.Annulus
