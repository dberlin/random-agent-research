module

public import ExteriorConeProjectionSum
public import ExteriorConeProjectionOps
public import ExteriorConeProjectionBound
import all ExteriorConeChebLift

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z
open Cone Finset Ops Set

variable {s w : ℕ} {b c : Laurent s w} {u : ℂ} {f g : ℝ → ℝ} {z a x : ℝ}

private lemma weighted_bound {p : Plane} (hp : Models b.data p) (hu : ‖u‖ = 1)
    (v : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hv : ∀ k ≤ order b, |v k| ≤ M) :
    |∑ j ∈ range b.data.rows, ∑ i ∈ range b.data.cols,
      coeff b p u j i * v (frequency b j)| ≤ (b.charge:ℝ) * M := by
  have term (j : ℕ) (hj : j ∈ range b.data.rows) (i : ℕ) :
      |coeff b p u j i * v (frequency b j)| ≤ |(((p.coeff j).coeff i : ℤ):ℝ)| / b.den * M := by
    rw [abs_mul]
    exact mul_le_mul (abs_coeff hu b p j i) (hv _ (frequency_le b (mem_range.mp hj)))
      (abs_nonneg _) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => term j hj i)).trans ?_)
  simp only [← sum_mul, ← sum_div]
  unfold charge
  push_cast
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp.abs_sum (by positivity)) hM

private lemma inside (hz : z ∈ Icc (-2.25:ℝ) 3.25) : (z+2.25)/5.5 ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (by linarith [hz.1]) (by norm_num),
    (div_le_iff₀ (by norm_num : (0:ℝ) < 5.5)).mpr (by linarith [hz.2])⟩

theorem Rep.value_bound (h : Rep u b f) (hu : ‖u‖ = 1) (hz : z ∈ Icc (-2.25:ℝ) 3.25) :
    |f z| ≤ (b.charge:ℝ) := by
  obtain ⟨p,hp,rfl⟩ := h.expansion
  simpa only [mul_one, Z.expansion] using weighted_bound hp hu (fun k => Hermite.mode k z)
    zero_le_one (fun k _ => cheb01_bound k (inside hz))

theorem Rep.slope_bound (h : Rep u b f) (hu : ‖u‖ = 1) (hz : z ∈ Icc (-2.25:ℝ) 3.25) :
    |deriv f z| ≤ (b.charge:ℝ) * (order b:ℝ)^2 := by
  obtain ⟨p,hp,rfl⟩ := h.expansion
  have hd : HasDerivAt (Z.expansion b p u)
      (∑ j ∈ range b.data.rows, ∑ i ∈ range b.data.cols,
        coeff b p u j i * deriv (Hermite.mode (frequency b j)) z) z := by
    unfold Z.expansion
    exact HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun i _ =>
      (Hermite.mode_differentiable (frequency b j) z).hasDerivAt.const_mul _
  rw [hd.deriv]
  refine weighted_bound hp hu (fun k => deriv (Hermite.mode k) z) (sq_nonneg _) ?_
  intro k hk
  refine le_trans (b := (k:ℝ)^2) ?_ (by gcongr)
  rw [(Hermite.mode_first k z).deriv, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/5.5)]
  linarith only [cheb01_deriv_bound k (inside hz), sq_nonneg (k:ℝ)]

theorem Rep.hermite_eq (h1 : Rep u b f) (h2 : Rep u c g) (hzero : (b-c).charge = 0)
    (hu : ‖u‖ = 1) (ha : a ∈ Icc (-2.25:ℝ) 3.25) (hx : x ∈ Icc (-2.25:ℝ) 3.25)
    (hne : x ≠ a) : hermite a x f = hermite a x g := by
  have h := (h1.sub h2 hu).bound hu ha hx hne
  rw [hermite_sub hne (h1.differentiable a) (h2.differentiable a), cost, hzero, zero_mul,
    Rat.cast_zero, Hermite.norm_le_iff, mul_zero, mul_zero] at h
  exact Hermite.ext (sub_eq_zero.mp (abs_nonpos_iff.mp h.1))
    (sub_eq_zero.mp (abs_nonpos_iff.mp h.2.1)) (sub_eq_zero.mp (abs_nonpos_iff.mp h.2.2))

end SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z
