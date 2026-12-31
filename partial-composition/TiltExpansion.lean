module

public import TiltEllipse

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt
open Finset
open scoped Classical
variable {I : Type} [Fintype I]

def value (b : I → ℝ) (g : Cube I → ℝ) :=
  unifAvg (fun x => prodDensity b x * walsh univ x * g x)

def transform (b v : I → ℝ) (g : Cube I → ℝ) (z : ℂ) :=
  unifAvg (fun x => (g x:ℂ) * ∏ i, ((b i:ℂ) + (bit i x:ℂ)*ellipse (coordS b i) (v i) z))

lemma at_base (b v : I → ℝ) (g : Cube I → ℝ) : transform b v g (-1) = (value b g:ℂ) := by
  unfold transform value unifAvg
  rw [smul_eq_mul,Complex.ofReal_mul,Complex.real_smul,Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [Complex.ofReal_mul,mul_comm (g x:ℂ),prodDensity,walsh,← prod_mul_distrib,Complex.ofReal_prod]
  apply congrArg (· * (g x:ℂ))
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : bit i x ^ 2 = 1 := sgn_sq _
  rw [add_mul,one_mul,mul_assoc,← sq,h,ellipse_base,mul_one,mul_one,Complex.ofReal_add,add_comm]

lemma expansion (b v : I → ℝ) (g : Cube I → ℝ) (z : ℂ) : transform b v g z =
    ∑ s : Finset I, ((walshCoeff g s:ℂ) * ∏ i ∈ sᶜ, (b i:ℂ)) *
      ∏ i ∈ s, ellipse (coordS b i) (v i) z := by
  have split (x : Cube I) :
      (∏ i, ((b i:ℂ) + (bit i x:ℂ)*ellipse (coordS b i) (v i) z)) =
      ∑ s : Finset I, (walsh s x:ℂ) * (∏ i ∈ s, ellipse (coordS b i) (v i) z) * ∏ i ∈ sᶜ, (b i:ℂ) := by
    simp_rw [add_comm (b _ : ℂ),Fintype.prod_add,prod_mul_distrib,walsh,Complex.ofReal_prod]
  unfold transform
  simp_rw [split,Finset.mul_sum,unifAvg_sum]
  apply sum_congr rfl
  intro s _
  unfold walshCoeff unifAvg
  rw [smul_eq_mul,Complex.ofReal_mul,Complex.real_smul,Complex.ofReal_sum,mul_assoc,mul_assoc]
  congr 1
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  rw [Complex.ofReal_mul]
  ring

variable {w v : I → ℝ} {D t : ℝ}

theorem support (b : I → ℝ) (hv : ∀ i, 0 ≤ v i) (budget : ∀ i, v i ≤ t*w i)
    (ht : 0 ≤ t) {g : Cube I → ℝ} (d : HasWeightedDeg w D g) :
    Modes (-(t*D)) (transform b v g) := by
  rw [funext (expansion b v g)]
  refine Modes.sum _ fun s _ => ?_
  by_cases hs : D < ∑ i ∈ s, w i
  · simpa only [d s hs,Complex.ofReal_zero,zero_mul] using Modes.single (-(t*D)) 0
  have h : (∑ i ∈ s, v i) ≤ t*D := by
    refine (sum_le_sum (s := s) (fun i _ => budget i)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt hs) ht
  refine ((Modes.fixed _).mul (Modes.prod s (w := fun i => -v i)
    (u := fun i => ellipse (coordS b i) (v i)) (fun i _ => ellipse_modes _ (hv i)))).mono ?_
  rw [zero_add,sum_neg_distrib]
  exact neg_le_neg h

end PartialComposition.ProductLaw.Tilt
