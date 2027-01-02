module

public import ExteriorConeSeedODE
public import ExteriorConeSeedInit
import ExteriorConeHomogeneousLift
import all ExteriorConeHornerSeeds
import all ExteriorConeMomentModel

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
open Set Filter Topology SignedTangent

local notation "I" => Icc (-2.25:ℝ) 3.25

def residual (τ α β : ℝ) (f : ℝ → ℝ) (z : ℝ) :=
  (1-τ*z^2)*deriv f z - (α*z*f z+β)

/-- Initial and radial equation tests for an ordinary physical-coordinate seed. -/
structure Accuracy (τ α β mid : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : Differentiable ℝ f
  initial : |f 0 - mid| ≤ 1/10^21
  diff : ∀ z ∈ I, DifferentiableAt ℝ (residual τ α β f) z
  value : ∀ z ∈ I, |residual τ α β f z| ≤ 1/10^22
  slope : ∀ z ∈ I, |deriv (residual τ α β f) z| ≤ 1/10^17

namespace Accuracy
variable {s : Strip} {n : ℕ} {K T x α β c : ℝ} {f g : ℝ → ℝ}

private lemma triangle {p q r : Hermite} (h : Horner.Close p q)
    (hr : (r-p).norm ≤ 0.98/10^14) : (q-r).norm ≤ 0.99/10^14 := by
  have hp : (q-p).norm ≤ 1/10^24 := by
    rw [Hermite.norm_le_iff]
    change |q.v-p.v| ≤ _ ∧ |q.b-p.b| ≤ _ ∧ |q.d-p.d| ≤ _
    rw [abs_sub_comm q.v, abs_sub_comm q.b, abs_sub_comm q.d]
    exact ⟨h.1, h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
  have he : q-r = (q-p)-(r-p) :=
    Hermite.ext (sub_sub_sub_cancel_right q.v r.v p.v).symm
      (sub_sub_sub_cancel_right q.b r.b p.b).symm (sub_sub_sub_cancel_right q.d r.d p.d).symm
  rw [he]
  exact (Hermite.norm_sub _ _).trans ((add_le_add hp hr).trans (by norm_num))

private lemma transfer {q : Hermite} (h : Accuracy (1/(n:ℝ)) α β c f)
    (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (hx : x ∈ I) (hne : x ≠ axis n K T)
    (hα : α ∈ Icc (0:ℝ) 1) (hg : C16.Seed.Equation n α (-β) g)
    (hi : |g 0-c| ≤ 1.9/10^20) (hq : Horner.Close (hermite (axis n K T) x g) q) :
    (q-hermite (axis n K T) x f).norm ≤ 0.99/10^14 := by
  have ht : 1/(n:ℝ) ∈ Icc (0:ℝ) (1/41) :=
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hs.1⟩
  have near (z : ℝ) (hz : z ∈ I) : ∀ᶠ y in 𝓝 z, y ∈ band n := by
    have hb := MomentModel.middle_band hs.1 hz
    exact Ioo_mem_nhds hb.1 hb.2
  apply triangle hq
  rw [← hermite_sub hne (h.smooth _) (hg _ (axis_band hs hT).2).1]
  refine ode_error ht hα (Horner.axis_mem hs hT) hx ?_ h.diff ?_ ?_ h.value h.slope
  · intro z hz
    filter_upwards [near z hz] with y hy
    exact (h.smooth y).fun_sub (hg y hy).1
  · intro z hz
    filter_upwards [near z hz] with y hy
    rw [deriv_fun_sub (h.smooth y) (hg y hy).1, residual,
      show (1:ℝ)/n*y^2 = y^2/n by ring, mul_sub, (hg y hy).2]
    ring
  refine (abs_sub_le (f 0) c (g 0)).trans ?_
  rw [abs_sub_comm c]
  exact (add_le_add h.initial hi).trans (by norm_num)

private lemma mass_coeff (hn : 41 ≤ (n:ℝ)) : 1-1/(n:ℝ) ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hn |>.trans (by norm_num)),
    sub_le_self _ (by positivity)⟩

theorem M_error (h : Accuracy (1/(n:ℝ)) (1-1/(n:ℝ)) (-1) (mid C14.coeff₀ (1/n)) f)
    (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (hx : x ∈ I) (hne : x ≠ axis n K T) :
    (Horner.M n (axis n K T) x - hermite (axis n K T) x f).norm ≤ 0.99/10^14 :=
  h.transfer hs hT hx hne (mass_coeff hs.1)
    (by rw [neg_neg]; exact C16.Seed.mass_equation (by linarith only [hs.1]))
    (initialM hs.1) (Horner.M_error hs hT hx hne)

theorem N_error (h : Accuracy (1/(n:ℝ)) 1 (-1) (mid C14.coeff₁ (1/n)) f)
    (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (hx : x ∈ I) (hne : x ≠ axis n K T) :
    (Horner.N n (axis n K T) x - hermite (axis n K T) x f).norm ≤ 0.99/10^14 :=
  h.transfer hs hT hx hne (by norm_num)
    (by rw [neg_neg]; exact C16.Seed.retained_equation (by linarith only [hs.1]))
    (initialN hs.1) (Horner.N_error hs hT hx hne)

theorem G_error (h : Accuracy (1/(n:ℝ)) (1-1/(n:ℝ)) 0 1 f)
    (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (hx : x ∈ I) (hne : x ≠ axis n K T) :
    (Horner.G n (axis n K T) x - hermite (axis n K T) x f).norm ≤ 0.99/10^14 :=
  h.transfer hs hT hx hne (mass_coeff hs.1)
    (by rw [neg_zero]; exact C16.Seed.G_equation (by linarith only [hs.1]))
    (by rw [initialG]; norm_num) (Horner.G_error hs hT hx hne)

end Accuracy
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
