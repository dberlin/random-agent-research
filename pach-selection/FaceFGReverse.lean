module

public import FaceFGNeedles

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set Real MeasureTheory

def reversed (w : Profile) : Profile := by
  refine ⟨fun t => w.val (1-t),fun _ => w.property.1 _,?_,convex_Icc _ _,?_⟩
  · intro t ht
    exact w.property.2.1 _ (fun h => ht ⟨by linarith only [h.2],by linarith only [h.1]⟩)
  intro x hx y hy u v hu hv huv
  have hr {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 1-t ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hh := w.property.2.2.2 (hr hx) (hr hy) hu hv huv
  simp only [smul_eq_mul] at hh ⊢
  rw [show 1-(u*x+v*y) = u*(1-x)+v*(1-y) by linarith only [huv]]
  exact hh

lemma reversed_integral (w : Profile) (f : ℝ → ℝ) :
    integralProfile (reversed w) f = integralProfile w (fun t => f (1-t)) := by
  unfold integralProfile
  have hh := intervalIntegral.integral_comp_sub_left (fun t => w.val t*f (1-t)) (a := 0) (b := 1) 1
  simp only [sub_self,sub_zero,sub_sub_cancel,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at hh
  exact hh

lemma reversed_normalized {w : Profile} (hw : w ∈ normalized) : reversed w ∈ normalized :=
  (reversed_integral w (fun _ => 1)).trans hw

lemma reversed_law (w : Profile) (x y : Plane) : segmentLaw (reversed w) y x = segmentLaw w x y := by
  funext g
  unfold segmentLaw
  rw [reversed_integral]
  have he (t : ℝ) : path y x (1-t) = path x y t := by rw [path,path,sub_sub_cancel,add_comm]
  simp_rw [he]

end PachSelection.Orthant.NeedleSelection
