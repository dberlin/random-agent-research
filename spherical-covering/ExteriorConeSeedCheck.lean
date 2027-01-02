module

public import ExteriorConeBankModel
public import ExteriorConeSeedOrigin
public import ExteriorConeSeedSeries
public import ExteriorConeSeedTransfer
public import ExteriorConeProjectionSlope

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
open Laurent Laurent.Z Real Set

inductive Kind | mass | retained | guide

namespace Kind

def start : Kind → Laurent 80 1023
  | .mass => packedMid C14.coeff₀
  | .retained => packedMid C14.coeff₁
  | .guide => 1

def alpha : Kind → Laurent 80 319
  | .retained => 1
  | _ => 1-tau

def beta : Kind → Laurent 80 319
  | .guide => 0
  | _ => -1

noncomputable def initial (τ : ℝ) : Kind → ℝ
  | .mass => mid C14.coeff₀ τ
  | .retained => mid C14.coeff₁ τ
  | .guide => 1

noncomputable def rate (τ : ℝ) : Kind → ℝ
  | .retained => 1
  | _ => 1-τ

noncomputable def constant : Kind → ℝ
  | .guide => 0
  | _ => -1

end Kind

/-- The initial-value comparison is purely univariate but has the extra
powers of eleven from the value of the normalized argument at zero. -/
def mismatch (k : Kind) (r : Rows) := (origin r - k.start).charge

def ode (k : Kind) (r : Rows) : Laurent 80 319 :=
  (1 - tau * (arg * arg))*derivative r - (k.alpha*arg*series r + k.beta)

def check (k : Kind) (r : Rows) (v : Sample) : Bool :=
  decide ((series r - v.plane 80 319).data.charge = 0) &&
  decide (mismatch k r ≤ 1/10^21) && decide ((ode k r).charge ≤ 1/10^22) &&
  decide ((ode k r).charge * (order (ode k r):ℚ)^2 ≤ 1/10^17)

noncomputable section
variable {u : ℂ} {τ : ℝ} {k : Kind} {r : Rows} {v : Sample}

lemma start_eval (hu : ‖u‖ = 1) (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ)) (k : Kind) :
    Scalar u k.start (fun _ => k.initial τ) := by
  cases k with
  | mass => exact scalarMid hu he _
  | retained => exact scalarMid hu he _
  | guide => exact Scalar.one u

lemma ode_eval (hu : ‖u‖ = 1) (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ)) (k : Kind) (r : Rows) :
    Scalar u (ode k r) (residual τ (k.rate τ) k.constant (value r τ)) := by
  have ht : Scalar u (tau : Laurent 80 319) (fun _ => τ) := Scalar.tauParam hu he
  have hz : Scalar u (arg : Laurent 80 319) (fun z => z) := Scalar.zParam u
  have hα : Scalar u k.alpha (fun _ => k.rate τ) := by
    cases k with
    | retained => exact Scalar.one u
    | _ => exact (Scalar.one u).sub ht hu
  have hβ : Scalar u k.beta (fun _ => k.constant) := by
    cases k with
    | guide => exact Scalar.zero u
    | _ => exact (Scalar.one u).neg
  have hp := ((Scalar.one u).sub (ht.mul (hz.mul hz)) hu).mul (scalarDerivative hu he r)
  have hq := ((hα.mul hz).mul (scalarSeries hu he r)).add hβ hu
  have eq : residual τ (k.rate τ) k.constant (value r τ) = fun z =>
      (1-τ*(z*z))*deriv (value r τ) z - (k.rate τ*z*value r τ z + k.constant) := by
    funext z
    rw [residual,sq]
  rw [eq]
  exact hp.sub hq hu

lemma accuracy (hu : ‖u‖ = 1) (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ)) (h : check k r v = true) :
    Accuracy τ (k.rate τ) k.constant (k.initial τ) (value r τ) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨_,hi⟩,hv⟩,hd⟩ := h
  have hr := (ode_eval hu he k r).rep
  refine ⟨(scalarSeries (s := 80) (w := 319) hu he r).rep.differentiable, ?_,
    fun z _ => hr.differentiable z, fun z hz => (hr.value_bound hu hz).trans ?_,
    fun z hz => (hr.slope_bound hu hz).trans ?_⟩
  · have h₀ := ((scalarOrigin hu he r).sub (start_eval hu he k) hu).rep.value_bound hu
      (show (0:ℝ) ∈ Icc (-2.25:ℝ) 3.25 by constructor <;> norm_num)
    have h' := (Rat.cast_le (K := ℝ)).mpr hi
    push_cast at h'
    exact h₀.trans h'
  · have h' := (Rat.cast_le (K := ℝ)).mpr hv
    push_cast at h'
    exact h'
  · have h' := (Rat.cast_le (K := ℝ)).mpr hd
    push_cast at h'
    exact h'

lemma decoded {f : ℝ → ℝ} {a x : ℝ} (hu : ‖u‖ = 1) (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ))
    (h : check k r v = true) (hf : Rep u (v.plane 80 319) f)
    (ha : a ∈ Icc (-2.25:ℝ) 3.25) (hx : x ∈ Icc (-2.25:ℝ) 3.25) (hne : x ≠ a) :
    hermite a x (value r τ) = hermite a x f := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  apply (scalarSeries hu he r).rep.hermite_eq hf _ hu ha hx hne
  rw [Laurent.charge,h.1.1.1,Nat.cast_zero,zero_div]

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
