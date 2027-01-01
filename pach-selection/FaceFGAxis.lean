module

public import FaceFGProjection
public import FaceFGSupport
public import FaceBrunnPlane

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open MeasureTheory Set Real Metric
open scoped RealInnerProductSpace

def transverse (e : Axis) := e.symm (0,1)

lemma transverse_decomp (e : Axis) (x : Plane) :
    x = e.symm ((e x).1,0)+(e x).2 • transverse e := by
  apply e.injective
  rw [transverse,map_add,map_smul,e.apply_symm_apply,e.apply_symm_apply]
  ext <;> simp

lemma transverse_axis {n : Plane} (hn : n ∈ sphere (0:Plane) 1) :
    ∃ e : Axis, MeasurePreserving e volume volume ∧ ⟪n,transverse e⟫ ≠ 0 := by
  let e : Axis := PlanarBM.coords
  by_cases he : ⟪n,transverse e⟫ = 0
  · let b : Axis := e.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
    have h : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
      rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
    refine ⟨b,h.comp PlanarBM.coords_preserving,?_⟩
    intro hb
    have hz : ⟪n,e.symm (1,0)⟫ = 0 := hb
    have hd : e.symm ((e n).1,0) = (e n).1 • e.symm (1,0) := by
      rw [← map_smul]; simp
    have hh : ⟪n,n⟫ = 0 := by
      calc
        _ = ⟪n,e.symm ((e n).1,0)+(e n).2 • transverse e⟫ := congrArg (fun x => ⟪n,x⟫) (transverse_decomp e n)
        _ = 0 := by rw [hd,inner_add_right,real_inner_smul_right,real_inner_smul_right,hz,he,mul_zero,mul_zero,add_zero]
    rw [mem_sphere,dist_zero_right] at hn
    rw [real_inner_self_eq_norm_sq,hn,one_pow] at hh
    exact one_ne_zero hh
  exact ⟨e,PlanarBM.coords_preserving,he⟩

def recover (e : Axis) (z n : Plane) (t : ℝ) : Plane :=
  e.symm (t,0)+((⟪n,z⟫-⟪n,e.symm (t,0)⟫)/⟪n,transverse e⟫) • transverse e

lemma recover_cont (e : Axis) (z n : Plane) : Continuous (recover e z n) := by
  unfold recover; fun_prop

lemma recover_line (e : Axis) {z n x : Plane} (hn : ⟪n,transverse e⟫ ≠ 0) (hx : ⟪n,x-z⟫ = 0) :
    recover e z n (e x).1 = x := by
  have h₀ := congrArg (fun y => ⟪n,y⟫) (transverse_decomp e x)
  change ⟪n,x⟫ = ⟪n,e.symm ((e x).1,0)+(e x).2 • transverse e⟫ at h₀
  rw [inner_add_right,real_inner_smul_right] at h₀
  rw [inner_sub_right] at hx
  have he : (⟪n,z⟫-⟪n,e.symm ((e x).1,0)⟫)/⟪n,transverse e⟫ = (e x).2 :=
    (div_eq_iff hn).mpr (by linarith only [hx,h₀])
  rw [recover,he]
  exact (transverse_decomp e x).symm

lemma recover_affine (e : Axis) (z n : Plane) (a b t : ℝ) :
    recover e z n (a+(b-a)*t) = (1-t) • recover e z n a+t • recover e z n b := by
  have he : (a+(b-a)*t,(0:ℝ)) = (1-t) • (a,(0:ℝ))+t • (b,(0:ℝ)) := by
    ext <;> simp
    ring
  unfold recover
  simp only [he,map_add,map_smul,inner_add_right,real_inner_smul_right,div_eq_mul_inv]
  module

end PachSelection.Orthant.NeedleSelection
