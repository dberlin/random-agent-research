module

public import ExteriorConeBankModel
public import ExteriorConeTensor

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16
open Real Finset

namespace Cone

/-- The first four channels are the signed fields. The last five isolate
all perturbations before taking absolute values in the control bounds. -/
structure SignedOutputs where
  A : ℝ
  J : ℝ
  V : ℝ
  W : ℝ
  eh : ℝ
  em : ℝ
  ec : ℝ
  jm : ℝ
  jc : ℝ

namespace SignedOutputs

def loss (o : SignedOutputs) := |o.eh| + o.em + |o.ec|

def charge (o : SignedOutputs) := |o.jm| + |o.jc|

/-- Contract a whole column as an ordinary scalar polynomial in `z`,
before evaluating its divided differences. -/
def column (b : Strip) (c : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (z : ℝ) :=
  ∑ i ∈ range (degree b+1), c i * f i z

variable {a x : ℝ} {f : ℕ → ℝ → ℝ}

private lemma column_sum (hne : x ≠ a) (hf : ∀ i, DifferentiableAt ℝ (f i) a)
    (b : Strip) (c : ℕ → ℝ) :
    hermite a x (column b c f) = Hermite.sum (range (degree b+1))
      (fun i => c i • hermite a x (f i)) := by
  unfold column
  rw [hermite_sum hne _ (fun i z => c i * f i z) (fun i _ => (hf i).const_mul _)]
  simp only [hermite_scale hne (hf _)]

lemma column_second (hne : x ≠ a) (hf : ∀ i, DifferentiableAt ℝ (f i) a)
    (b : Strip) (c : ℕ → ℝ) :
    (hermite a x (column b c f)).d =
      ∑ i ∈ range (degree b+1), c i * (hermite a x (f i)).d := by
  rw [column_sum hne hf]
  rfl

lemma column_first (hne : x ≠ a) (hf : ∀ i, DifferentiableAt ℝ (f i) a)
    (b : Strip) (c : ℕ → ℝ) :
    Hermite.first a x (hermite a x (column b c f)) =
      ∑ i ∈ range (degree b+1), c i * Hermite.first a x (hermite a x (f i)) := by
  rw [column_sum hne hf, Hermite.first, Hermite.sum]
  dsimp only
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  change c i * (hermite a x (f i)).b + (x-a)*(c i * (hermite a x (f i)).d) = _
  rw [Hermite.first, mul_add, mul_left_comm (x-a)]

lemma column_value (a x : ℝ) (b : Strip) (c : ℕ → ℝ) (f : ℕ → ℝ → ℝ) :
    Hermite.value a x (hermite a x (column b c f)) =
      ∑ i ∈ range (degree b+1), c i * Hermite.value a x (hermite a x (f i)) := by
  simp only [Hermite.value_hermite, column]

/-- The physical radius is `R`, not the normalized homogeneous variable.
The negative polynomial is needed only for `x < 0`; zero uses mass alone. -/
def ofKernels (b : Strip) (R τ T x ℓ : ℝ) (positive : Bool)
    (M N G Y₁ HQ HY CQ CY BP : ℝ → ℝ) : SignedOutputs :=
  let a := (R-1/R)*T/(1-τ)
  let D₂ := fun f => (hermite a x f).d
  let D₁ := fun f => Hermite.first a x (hermite a x f)
  let V := R*N x
  let d := R*((R^2-1)/(1-τ)-R*x*V)
  { A := ℓ*D₂ G - T*D₂ HQ + (1-τ)*R*D₂ HY - D₂ M - R*D₁ CQ
    J := R*D₁ CY - D₁ BP + b.b.theta*R*CQ x
    V := V
    W := if positive then M x else M x + b.b.ap*(ℓ*G x - 1.01*M x + b.b.beta*d)
    eh := (Left.dhShift b:ℝ)*(T*D₂ N - (1-τ)*R*D₂ Y₁)
    em := 0.00001*D₂ M
    ec := ((Left.dcShift b:ℝ)+0.00001)*(R*D₁ N)
    jm := 0.005*D₁ M
    jc := (Left.dcShift b:ℝ)*(R*(D₁ Y₁ + b.b.theta*N x)) }

lemma axis_eq {b : Strip} {n : ℕ} {K : ℝ} (hs : b.Covers n K) (T : ℝ) :
    (√K-1/√K)*T/(1-1/(n:ℝ)) = axis n K T := by
  have hn : 0 < (n:ℝ) := by linarith [hs.1]
  have hk : 0 < K := zero_lt_one.trans hs.2.1
  have hd : 0 < (n:ℝ)-1 := by linarith [hs.1]
  unfold axis regularA
  have hr : 0 < √K := sqrt_pos.mpr hk
  rw [show √K-1/√K = (K-1)/√K by
    rw [sub_div, show K/√K = √K from (div_eq_iff hr.ne').mpr (mul_self_sqrt hk.le).symm],
    show 1-1/(n:ℝ) = ((n:ℝ)-1)/n by rw [sub_div, div_self hn.ne']]
  field_simp

end SignedOutputs

namespace Model

def signedOutputs (b : Strip) (n : ℕ) (K T a x : ℝ) (v : Model) : SignedOutputs where
  A := v.price b n K T a x
  J := v.aux b n K a x
  V := v.velocity K a x
  W := v.weight b n K a x
  eh := (Left.dhShift b:ℝ)*(T*(v.q 1).d - (1-1/(n:ℝ))*√K*(v.y 1).d)
  em := 0.00001*(v.p 0).d
  ec := ((Left.dcShift b:ℝ)+0.00001)*(√K*Hermite.first a x (v.q 1))
  jm := 0.005*Hermite.first a x (v.p 0)
  jc := (Left.dcShift b:ℝ)*(√K*(Hermite.first a x (v.y 1) + b.b.theta*Hermite.value a x (v.q 1)))

lemma signed_loss (b : Strip) (n : ℕ) (K T a x : ℝ) (v : Model) :
    (v.signedOutputs b n K T a x).loss = v.loss b n K T a x := by
  have hh : 0 ≤ (Left.dhShift b:ℝ) := by cases b <;> norm_num [Left.dhShift]
  have hc : 0 ≤ (Left.dcShift b:ℝ) + 0.00001 := by cases b <;> norm_num [Left.dcShift]
  unfold SignedOutputs.loss signedOutputs loss
  dsimp only
  rw [abs_mul, abs_of_nonneg hh, abs_mul, abs_of_nonneg hc]

lemma signed_charge (b : Strip) (n : ℕ) (K T a x : ℝ) (v : Model) :
    (v.signedOutputs b n K T a x).charge = v.charge b K a x := by
  have hc : 0 ≤ (Left.dcShift b:ℝ) := by cases b <;> norm_num [Left.dcShift]
  unfold SignedOutputs.charge signedOutputs charge
  dsimp only
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.005), abs_mul, abs_of_nonneg hc]

end Model
end Cone

namespace Laurent.Z.Bank.Decodes
open Cone SignedOutputs

variable {s w n : ℕ} {u : ℂ} {d : Bank} {b : Strip} {K T x : ℝ} {positive : Bool}

/-- Each order `i+1` of Q and Y, and order `i` of P, has degree `i`
in `(T, √K/2.45)`. The shifts are applied only after the columns are summed. -/
def outputs (v : Decodes d s w u) (b : Strip) (n : ℕ) (K T x : ℝ) (positive : Bool) :=
  let R := √K
  let r := R/2.45
  let τ := 1/(n:ℝ)
  let q := fun i => v.kept T r (i+1)
  let y := fun i => v.tilted T r (i+1)
  ofKernels b R τ T x (L b n K) positive v.M (v.Q 1 0) v.G (v.Y 1 0)
    (column b (C16.H b n K) q) (column b (C16.H b n K) y)
    (column b (C16.C b n K) q) (column b (C16.C b n K) y)
    (column b (C16.B b n K) (v.plain τ T r))

lemma tilted_one (v : Decodes d s w u) (T r : ℝ) : v.tilted T r 1 = v.Y 1 0 := by
  funext z
  simp [tilted, homogeneous]

variable (v : Decodes d s w u) (hu : ‖u‖ = 1) (he : u + u⁻¹ = 2*((82*(1/n)-1:ℝ):ℂ))
    (hs : b.Covers n K) (hne : x ≠ axis n K T) (hside : positive = true ↔ 0 ≤ x)
include hu he hs hne hside

theorem outputs_eq : v.outputs b n K T x positive =
    (v.model n K T x).signedOutputs b n K T (axis n K T) x := by
  have h := v.smooth hu he T (√K/2.45)
  have hp := fun i => (h i).1 (axis n K T)
  have hq := fun i => (h (i+1)).2.1 (axis n K T)
  have hy := fun i => (h (i+1)).2.2 (axis n K T)
  unfold outputs ofKernels model Model.ofFunctions Model.signedOutputs Model.price Model.aux
    Model.weight Model.velocity
  dsimp only
  rw [SignedOutputs.axis_eq hs, sq_sqrt (zero_lt_one.trans hs.2.1).le,
    column_second hne hq, column_second hne hy, column_first hne hq,
    column_first hne hy, column_first hne hp]
  simp only [column, Hermite.value_hermite, plain_zero, kept_one, tilted_one, hside]

theorem safe_of_tensor {d₁ d₂ d₃ d₄ : ℕ} (p : Tensor.Point)
    {A W V J : Tensor d₁ d₂ d₃ d₄}
    (h : ∀ i j k l, Feasible b (A i j k l) (W i j k l) (V i j k l) (J i j k l))
    (hA : Tensor.eval p A ≤ (v.outputs b n K T x positive).A -
      (v.outputs b n K T x positive).loss - 0.0021)
    (hW : Tensor.eval p W ≤ (v.outputs b n K T x positive).W - 0.0001)
    (hV : |(v.outputs b n K T x positive).V| + 0.0001 ≤ Tensor.eval p V)
    (hJ : |(v.outputs b n K T x positive).J| + (v.outputs b n K T x positive).charge +
      0.0021 ≤ Tensor.eval p J) :
    (v.model n K T x).Safe b n K T (axis n K T) x := by
  rw [v.outputs_eq hu he hs hne hside] at hA hW hV hJ
  rw [Model.signed_loss] at hA
  rw [Model.signed_charge] at hJ
  exact Tensor.safe p h hA hW hV hJ

end Laurent.Z.Bank.Decodes
end SphericalCovering.AngularLoss.Exterior.C16
