module

public import ExteriorConeSignedOutputs

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16
open Real

namespace Cone.SignedOutputs

/-- Only `U` needs two divided differences in the principal fields. The
same `B` serves as a first difference in the price and a value in the
auxiliary field. `LG` already includes its scalar multiplier. -/
def grouped (b : Strip) (R τ T x : ℝ) (positive : Bool)
    (U B C M N LG Y₁ : ℝ → ℝ) : SignedOutputs :=
  let a := (R-1/R)*T/(1-τ)
  let D₂ := fun f => (hermite a x f).d
  let D₁ := fun f => Hermite.first a x (hermite a x f)
  let V := R*N x
  let d := R*((R^2-1)/(1-τ)-R*x*V)
  { A := D₂ U + D₁ B
    J := D₁ C - b.b.theta*B x
    V := V
    W := if positive then M x else M x + b.b.ap*(LG x - 1.01*M x + b.b.beta*d)
    eh := (Left.dhShift b:ℝ)*(T*D₂ N - (1-τ)*R*D₂ Y₁)
    em := 0.00001*D₂ M
    ec := ((Left.dcShift b:ℝ)+0.00001)*(R*D₁ N)
    jm := 0.005*D₁ M
    jc := (Left.dcShift b:ℝ)*(R*(D₁ Y₁ + b.b.theta*N x)) }

lemma ofKernels_eq_grouped (b : Strip) (R τ T x ℓ : ℝ) (positive : Bool)
    (M N G Y₁ HQ HY CQ CY BP : ℝ → ℝ) (hne : x ≠ (R-1/R)*T/(1-τ))
    (hM : Differentiable ℝ M) (hG : Differentiable ℝ G)
    (hHQ : Differentiable ℝ HQ) (hHY : Differentiable ℝ HY)
    (hCQ : Differentiable ℝ CQ) (hCY : Differentiable ℝ CY) (hBP : Differentiable ℝ BP) :
    ofKernels b R τ T x ℓ positive M N G Y₁ HQ HY CQ CY BP =
      grouped b R τ T x positive
        (fun z => ℓ*G z - M z - T*HQ z + (1-τ)*R*HY z)
        (fun z => -R*CQ z) (fun z => R*CY z - BP z) M N (fun z => ℓ*G z) Y₁ := by
  let a := (R-1/R)*T/(1-τ)
  change x ≠ a at hne
  have hu : (hermite a x (fun z => ℓ*G z - M z - T*HQ z + (1-τ)*R*HY z)).d =
      ℓ*(hermite a x G).d - (hermite a x M).d - T*(hermite a x HQ).d +
        (1-τ)*R*(hermite a x HY).d := by
    simp (disch := fun_prop) only [hermite_add hne, hermite_sub hne, hermite_scale hne]
    rfl
  have hb : Hermite.first a x (hermite a x (fun z => -R*CQ z)) =
      -R*Hermite.first a x (hermite a x CQ) := by
    rw [hermite_scale hne (hCQ _)]
    change -R*(hermite a x CQ).b + (x-a)*(-R*(hermite a x CQ).d) = _
    rw [Hermite.first, mul_add, mul_left_comm (x-a)]
  have hc : Hermite.first a x (hermite a x (fun z => R*CY z - BP z)) =
      R*Hermite.first a x (hermite a x CY) - Hermite.first a x (hermite a x BP) := by
    rw [hermite_sub hne ((hCY _).const_mul _) (hBP _), hermite_scale hne (hCY _)]
    change R*(hermite a x CY).b - (hermite a x BP).b +
      (x-a)*(R*(hermite a x CY).d - (hermite a x BP).d) = _
    unfold Hermite.first
    ring
  unfold ofKernels grouped
  dsimp only
  rw [hu, hb, hc]
  congr 1 <;> ring

lemma column_differentiable (b : Strip) (c : ℕ → ℝ) {f : ℕ → ℝ → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) : Differentiable ℝ (column b c f) :=
  Differentiable.fun_sum fun i _ => (hf i).const_mul _

end Cone.SignedOutputs

namespace Laurent.Z.Bank.Decodes
open Cone SignedOutputs

variable {s w n : ℕ} {u : ℂ} {d : Bank} {b : Strip} {K T x : ℝ} {positive : Bool}

/-- Contract the ordinary scalar columns into three signed polynomials
before applying any Hermite kernels. -/
def groupedOutputs (v : Decodes d s w u) (b : Strip) (n : ℕ) (K T x : ℝ) (positive : Bool) :=
  let R := √K
  let r := R/2.45
  let τ := 1/(n:ℝ)
  let q := fun i => v.kept T r (i+1)
  let y := fun i => v.tilted T r (i+1)
  let LG := fun z => L b n K * v.G z
  let U := fun z => LG z - v.M z - T*column b (C16.H b n K) q z +
    (1-τ)*R*column b (C16.H b n K) y z
  let B := fun z => -R*column b (C16.C b n K) q z
  let C := fun z => R*column b (C16.C b n K) y z - column b (C16.B b n K) (v.plain τ T r) z
  grouped b R τ T x positive U B C v.M (v.Q 1 0) LG (v.Y 1 0)

theorem outputs_eq_grouped (v : Decodes d s w u) (hu : ‖u‖ = 1)
    (he : u + u⁻¹ = 2*((82*(1/n)-1:ℝ):ℂ)) (hs : b.Covers n K) (hne : x ≠ axis n K T) :
    v.outputs b n K T x positive = v.groupedOutputs b n K T x positive := by
  have h := v.smooth hu he T (√K/2.45)
  have hp := fun i => (h i).1
  have hq := fun i => (h (i+1)).2.1
  have hy := fun i => (h (i+1)).2.2
  unfold outputs groupedOutputs
  dsimp only
  apply ofKernels_eq_grouped
  · rwa [SignedOutputs.axis_eq hs]
  · exact v.mass.differentiable
  · exact v.guide.differentiable
  · exact column_differentiable _ _ hq
  · exact column_differentiable _ _ hy
  · exact column_differentiable _ _ hq
  · exact column_differentiable _ _ hy
  · exact column_differentiable _ _ hp

end Laurent.Z.Bank.Decodes
end SphericalCovering.AngularLoss.Exterior.C16
