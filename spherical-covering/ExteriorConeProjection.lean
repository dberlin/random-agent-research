module

public import ExteriorLaurentGrid
public import ExteriorPlaneCharge

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z
open Ops Polynomial

variable {s w : ℕ} {u y : ℂ} {z : ℝ} {b c : Laurent s w} {p q : Plane}

/-- The second coordinate ranges over the entire common interval for the
axis and argument, not over one of the smaller sign domains. -/
def Root (z : ℝ) (y : ℂ) := y ≠ 0 ∧ y + y⁻¹ = 2*((z-0.5)/2.75:ℝ)

lemma root_exists (z : ℝ) : ∃ y : ℂ, Root z y := by
  let t : ℂ := ((z-0.5)/2.75:ℝ)
  have sq (b : ℝ) : ∃ r : ℂ, r^2 = b := by
    rcases le_total 0 b with h|h
    · exact ⟨Real.sqrt b,by rw [← Complex.ofReal_pow,Real.sq_sqrt h]⟩
    · exact ⟨Complex.I * Real.sqrt (-b),by
        rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (neg_nonneg.mpr h),
          Complex.ofReal_neg]; ring⟩
  obtain ⟨r,hr⟩ := sq (((z-0.5)/2.75)^2-1)
  rw [Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one] at hr
  have he : (t+r)*(t-r) = 1 := by
    rw [← sq_sub_sq,show r^2 = t^2-1 from hr]
    ring
  have h : t+r ≠ 0 := by intro h; rw [h,zero_mul] at he; exact zero_ne_one he
  have hi : (t+r)⁻¹ = t-r := by rw [inv_eq_one_div,div_eq_iff h,mul_comm,he]
  exact ⟨t+r,h,by rw [hi]; change t+r+(t-r) = 2*t; ring⟩

lemma Root.inv (h : Root z y) : Root z y⁻¹ :=
  ⟨inv_ne_zero h.1,by rw [inv_inv,add_comm,h.2]⟩

def sample (b : Laurent s w) (p : Plane) (u y : ℂ) :=
  Plane.atXY u y p / (b.den * u^b.i * y^b.j)

def project (b : Laurent s w) (p : Plane) (u y : ℂ) : ℝ :=
  ((sample b p u y + sample b p u y⁻¹)/2).re

/-- A single plane must work for every argument. Existentially choosing
an unrelated witness at each point would not justify differentiation. -/
def Rep (u : ℂ) (b : Laurent s w) (f : ℝ → ℝ) : Prop :=
  0 < b.den ∧ ∃ p, Models b.data p ∧ ∀ z y, Root z y → project b p u y = f z

def Scalar (u : ℂ) (b : Laurent s w) (f : ℝ → ℝ) : Prop :=
  0 < b.den ∧ ∃ p, Models b.data p ∧ ∀ z y, Root z y → sample b p u y = (f z : ℂ)

lemma Scalar.rep {f : ℝ → ℝ} (h : Scalar u b f) : Rep u b f := by
  obtain ⟨hd,p,hp,h⟩ := h
  refine ⟨hd,p,hp,fun z y hy => ?_⟩
  rw [project,h z y hy,h z _ hy.inv,← two_mul,mul_div_cancel_left₀ _ (by norm_num),Complex.ofReal_re]

lemma sample_mul (b c : Laurent s w) (p q : Plane) (u y : ℂ) :
    sample (b*c) (p*q) u y = sample b p u y * sample c q u y := by
  change Plane.atXY u y (p*q) / (((b.den*c.den:ℕ):ℂ)*u^(b.i+c.i)*y^(b.j+c.j)) = _
  rw [map_mul,pow_add,pow_add,Nat.cast_mul,sample,sample,div_mul_div_comm]
  congr 1
  ring

lemma Scalar.mul_rep {f g : ℝ → ℝ} (h : Scalar u b f) (k : Rep u c g) :
    Rep u (b*c) (fun z => f z * g z) := by
  obtain ⟨hb,p,hp,h⟩ := h
  obtain ⟨hc,q,hq,k⟩ := k
  refine ⟨Nat.mul_pos hb hc,_,hp.mul hq,fun z y hy => ?_⟩
  change _ = f z * g z
  rw [← k z y hy,project,project,sample_mul,sample_mul,h z y hy,h z _ hy.inv,← mul_add,
    mul_div_assoc,Complex.re_ofReal_mul]

lemma Scalar.mul {f g : ℝ → ℝ} (h : Scalar u b f) (k : Scalar u c g) :
    Scalar u (b*c) (fun z => f z * g z) := by
  obtain ⟨hb,p,hp,h⟩ := h
  obtain ⟨hc,q,hq,k⟩ := k
  exact ⟨Nat.mul_pos hb hc,_,hp.mul hq,fun z y hy => by rw [sample_mul,h z y hy,k z y hy,Complex.ofReal_mul]⟩

end SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z
