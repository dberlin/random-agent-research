module

public import ExteriorConeStability
public import ExteriorConeMomentModel
public import ExteriorCheb

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Hermite
open SignedTangent Set

def mode (k : ℕ) (z : ℝ) := cheb01 k ((z+2.25)/5.5)

def gain (k : ℕ) : ℚ := 1 + (k:ℚ)^2/11 + (k:ℚ)^4/363

lemma mode_eq (k : ℕ) (z : ℝ) : mode k z = cheb ((z-0.5)/2.75) k := by
  unfold mode cheb01
  congr 1
  ring

lemma gain_mono : Monotone gain := by
  intro i j hij
  unfold gain
  gcongr

private lemma scale_deriv (z : ℝ) :
    HasDerivAt (fun y : ℝ => (y+2.25)/5.5) (1/5.5) z :=
  ((hasDerivAt_id' z).add_const _).div_const _

private lemma mode_first (k : ℕ) (z : ℝ) :
    HasDerivAt (mode k) (deriv (cheb01 k) ((z+2.25)/5.5) * (1/5.5)) z :=
  (cheb01_deriv k _).comp z (scale_deriv z)

lemma mode_differentiable (k : ℕ) : Differentiable ℝ (mode k) :=
  fun z => (mode_first k z).differentiableAt

private lemma mode_second_deriv (k : ℕ) (z : ℝ) :
    HasDerivAt (deriv (mode k))
      (deriv (deriv (cheb01 k)) ((z+2.25)/5.5) * (1/5.5) * (1/5.5)) z := by
  rw [show deriv (mode k) = _ from funext fun y => (mode_first k y).deriv]
  exact ((cheb01_second k _).comp z (scale_deriv z)).mul_const _

local notation "I" => Icc (-2.25:ℝ) 3.25

lemma mode_bound {a x : ℝ} (ha : a ∈ I) (hx : x ∈ I) (k : ℕ) :
    (hermite a x (mode k)).norm ≤ (gain k:ℝ) := by
  have inside (y : ℝ) (hy : y ∈ I) : (y+2.25)/5.5 ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith [hy.1]) (by norm_num),
      (div_le_iff₀ (by norm_num : (0:ℝ) < 5.5)).mpr (by linarith [hy.2])⟩
  have hg : (gain k:ℝ) = 1 + (k:ℝ)^2/11 + (k:ℝ)^4/363 := by
    unfold gain
    push_cast
    rfl
  have h1 : 1 ≤ (gain k:ℝ) := by
    rw [hg]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have first (y : ℝ) (hy : y ∈ I) : |deriv (mode k) y| ≤ 4*(gain k:ℝ) := by
    rw [(mode_first k y).deriv, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/5.5), hg]
    linarith only [cheb01_deriv_bound k (inside y hy), sq_nonneg ((k:ℝ)^2)]
  have second (y : ℝ) (hy : y ∈ I) : |deriv (deriv (mode k)) y| ≤ 16*(gain k:ℝ) := by
    rw [(mode_second_deriv k y).deriv, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 1/5.5), hg]
    linarith only [cheb01_second_bound k (inside y hy), sq_nonneg (k:ℝ)]
  rw [norm_le_iff]
  refine ⟨(cheb01_bound k (inside a ha)).trans h1, first a ha, ?_⟩
  have hd (y : ℝ) : DifferentiableAt ℝ (mode k) y ∧
      DifferentiableAt ℝ (fun _ : ℝ => (0:ℝ)) y :=
    ⟨mode_differentiable k y, differentiableAt_const _⟩
  have h := MomentModel.divided_bounds (ε := 16*(gain k:ℝ)) (by linarith) ha hx
    (fun y _ => hd y) (Filter.Eventually.of_forall hd)
    (fun y _ => ⟨(mode_second_deriv k y).differentiableAt, by simp⟩)
    (fun y hy => by simp; linarith [first y hy])
    (fun y hy => by simpa using second y hy)
  have hz : diffAt a (fun _ : ℝ => (0:ℝ)) = fun _ => 0 := by
    funext y
    simp [diffAt]
  simpa only [hermite, hz, sub_zero] using h.2

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Hermite
