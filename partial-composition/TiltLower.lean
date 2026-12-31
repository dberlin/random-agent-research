module

public import TiltSubcube
public import TiltProfile
public import LawKernel
import all ProductLawConverse

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt
open Finset Real
open scoped Classical
variable {I : Type} [Fintype I] {w b : I → ℝ} {t A : ℝ}

/-- Lower half of (lawtilt). The inactive factors of the correlation
    are the actual means, not normalization constants for a new law. -/
theorem lower (hw : ∀ i, 0 < w i) (hn : ∀ i, 0 ≤ b i) (hb : ∀ i, b i ≤ 1)
    (ht : 0 ≤ t) (ha : 0 < A) :
    ∃ g : Cube I → ℝ, (∀ x, |g x| ≤ 1) ∧ HasWeightedDeg w (center w b t+A) g ∧
      exp (t*(center w b t-A)) * scale w b t * (1 - π^2*spread w b t/(2*A^2)) ≤ value b g := by
  have h (i) : |b i| ≤ 1 := by rw [abs_of_nonneg (hn i)]; exact hb i
  let J := {i // live w b t i}
  let u : J → ℝ := fun i => w i.val
  let c : J → ℝ := fun i => b i.val
  have strict (i : J) : c i < 1 :=
    active_strict (unit h i.val) (hb i.val) (mul_nonneg ht (hw i.val).le) i.property
  have act (i : J) : c i / (1+coordS c i) < exp (-(t*u i)) := i.property
  obtain ⟨p,hp,hi,hm,hi₂,hm₂,band⟩ := Cosine.sharp_kernel ha
  obtain ⟨g,bound,degree,test⟩ := blaschke_filtered_test (w := u) (b := c) (fun i => hw i.val)
    (fun i => hn i.val) strict ht ha hp hi hm hi₂ hm₂ band act
  rw [center_split h,spread_split h,scale_split h]
  refine ⟨inflate (live w b t) g,fun _ => bound _,lift_degree _ degree,?_⟩
  rw [split_value,← mul_assoc,mul_right_comm _ (∏ j : {i // ¬live w b t i}, b j.val)]
  exact mul_le_mul_of_nonneg_right test (prod_nonneg fun i _ => hn i.val)

end PartialComposition.ProductLaw.Tilt
