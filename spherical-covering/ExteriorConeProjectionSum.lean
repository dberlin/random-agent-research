module

public import ExteriorConeProjection
public import ExteriorConeChebLift
import all ExteriorLaurentGrid

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z
open Ops Finset Cone

variable {s w : ℕ} {b : Laurent s w} {u y : ℂ} {z : ℝ} {p : Plane}

def frequency (b : Laurent s w) (j : ℕ) := j-b.j+(b.j-j)

def order (b : Laurent s w) := max b.j (b.data.rows-1-b.j)

lemma frequency_le (b : Laurent s w) {j : ℕ} (h : j < b.data.rows) : frequency b j ≤ order b := by
  unfold frequency order
  omega

def coeff (b : Laurent s w) (p : Plane) (u : ℂ) (j i : ℕ) :=
  ((((p.coeff j).coeff i : ℤ):ℂ) * u^i / (b.den * u^b.i)).re

lemma abs_coeff (hu : ‖u‖ = 1) (b : Laurent s w) (p : Plane) (j i : ℕ) :
    |coeff b p u j i| ≤ |(((p.coeff j).coeff i : ℤ):ℝ)| / b.den := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_div,norm_mul,norm_mul,norm_pow,norm_pow,hu,one_pow,one_pow,mul_one,mul_one,
    Complex.norm_natCast,Complex.norm_intCast]

private lemma ratio {j k : ℕ} (hy : y ≠ 0) (hle : k ≤ j) : y^j/y^k = y^(j-k) := by
  rw [div_eq_iff (pow_ne_zero k hy),← pow_add,Nat.sub_add_cancel hle]

lemma symmetric_mode (b : Laurent s w) (hy : Root z y) (j : ℕ) :
    y^j/y^b.j + (y⁻¹)^j/(y⁻¹)^b.j = 2*(Hermite.mode (frequency b j) z : ℂ) := by
  rw [Hermite.mode_eq,symmetric hy.1 hy.2]
  unfold frequency
  rcases le_total b.j j with h|h
  · rw [Nat.sub_eq_zero_of_le h,add_zero,ratio hy.1 h,ratio hy.inv.1 h]
  · rw [Nat.sub_eq_zero_of_le h,zero_add,add_comm,inv_pow,inv_pow,inv_div_inv,
      ratio hy.1 h,inv_pow,← ratio hy.1 h,inv_div]

/-- Only the physical coordinate is differentiated. The reciprocal-coordinate
phase is fixed, so it can be absorbed into each real coefficient. -/
def expansion (b : Laurent s w) (p : Plane) (u : ℂ) (z : ℝ) :=
  ∑ j ∈ range b.data.rows, ∑ i ∈ range b.data.cols,
    coeff b p u j i * Hermite.mode (frequency b j) z

lemma expansion_eq (hp : Models b.data p) (hy : Root z y) :
    project b p u y = expansion b p u z := by
  unfold project sample expansion
  rw [hp.eval_sum,hp.eval_sum,sum_div,sum_div,← sum_add_distrib,sum_div,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_div,sum_div,← sum_add_distrib,sum_div,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  let c := (((p.coeff j).coeff i : ℤ):ℂ)*u^i/(b.den*u^b.i)
  change ((_ + _)/2 : ℂ).re = c.re * _
  rw [mul_comm c.re,← Complex.re_ofReal_mul,mul_comm _ c]
  apply congrArg Complex.re
  rw [div_eq_iff (by norm_num : (2:ℂ) ≠ 0),mul_assoc c,mul_comm _ (2:ℂ),← symmetric_mode b hy j]
  unfold c
  rw [mul_add,div_mul_div_comm,div_mul_div_comm]

lemma Rep.expansion {f : ℝ → ℝ} (h : Rep u b f) :
    ∃ p, Models b.data p ∧ f = Z.expansion b p u := by
  obtain ⟨_,p,hp,he⟩ := h
  refine ⟨p,hp,funext fun z => ?_⟩
  obtain ⟨y,hy⟩ := root_exists z
  exact (he z y hy).symm.trans (expansion_eq hp hy)

lemma Rep.differentiable {f : ℝ → ℝ} (h : Rep u b f) : Differentiable ℝ f := by
  obtain ⟨p,_,rfl⟩ := h.expansion
  exact Differentiable.fun_sum fun j _ => Differentiable.fun_sum fun _ _ =>
    (Hermite.mode_differentiable (frequency b j)).const_mul _

end SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z
