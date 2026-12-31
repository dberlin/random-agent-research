module

public import PachLiftSlice
public import PachConeGame
public import PachBodySupport

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound
open Matrix Finset ApexSection OrthantWitness ConeRow
open scoped RealInnerProductSpace
variable {k : ℕ}
local notation "ι" => Fin (k+1)
local notation "E" => ApexSection.V k
local notation "F" => ApexSection.V (k+1)

lemma independent (x : ι → E) (hx : (ballAugment x).det ≠ 0) : AffineIndependent ℝ x := by
  rw [affineIndependent_iff_of_fintype]
  intro a ha he i
  rw [weightedVSub_eq_linear_combination univ (p := x) ha] at he
  have h : a ᵥ* ballAugment x = 0 := by
    rw [vecMul_eq_sum]
    funext j
    cases j using Fin.cases with
    | zero => simpa using ha
    | succ j => simpa [WithLp.ofLp_sum] using congrArg (fun y : E => y j) he
  by_contra hn
  exact hx (exists_vecMul_eq_zero_iff.mp ⟨a,fun h₀ => hn (congrFun h₀ i),h⟩)

lemma closed_cone (x : ι → E) (hx : (ballAugment x).det ≠ 0) (i : ι) :
    IsClosed (ballCone x i 0) := by
  have hd : LinearMap.det (edges x i).toLin' ≠ 0 := by
    rw [LinearMap.det_toLin',← abs_ne_zero,edges_det,abs_ne_zero]
    exact hx
  let e := ((edges x i).toLin'.equivOfDetNeZero hd).toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm
  have he := BodyCone.translated_chart Set.univ x i 0
  simp only [Set.univ_inter,BodyCone.coefficients,Set.mem_univ,and_true,BodyCone.chart,zero_add] at he
  have hmap : BodyCone.chart x i 0 = e.toHomeomorph := by
    funext u
    exact zero_add (ConeRow.liftEdges x i u)
  rw [he,hmap]
  exact e.toHomeomorph.isClosedMap _ (isClosed_Ici (a := (0 : Fin k → ℝ)))

lemma cone_smul (x : ι → E) (i : ι) {r : ℝ} (hr : 0 < r) {y : E}
    (hy : y ∈ ballCone x i 0) : r • y ∈ ballCone x i 0 := by
  obtain ⟨t,ht,rfl⟩ := hy
  refine ⟨fun j => r*t j,fun j => mul_nonneg hr.le (ht j),?_⟩
  simp only [zero_add,Finset.smul_sum,mul_smul]

lemma radial_cone (x : ι → E) (i : ι) : Radial (ballCone x i 0) := by
  intro r hr y
  refine ⟨fun h => ?_,cone_smul x i hr⟩
  simpa only [inv_smul_smul₀ hr.ne'] using cone_smul x i (inv_pos.mpr hr) h

def horizontal : E →ₗ[ℝ] F where
  toFun x := WithLp.toLp 2 (Fin.cons 0 (fun j : Fin k => x j))
  map_add' x y := by
    ext i
    cases i using Fin.cases <;> simp
  map_smul' a x := by
    ext i
    cases i using Fin.cases <;> simp

def lift (x : E) : F := WithLp.toLp 2 (Fin.cons 1 (fun j : Fin k => x j))

lemma lift_pos (x : E) : 0 < ‖lift x‖ := by
  apply norm_pos_iff.mpr
  intro h
  exact one_ne_zero (show (1:ℝ) = 0 from congrArg (fun y : F => y 0) h)

def direction (x : E) : Sphere (k+1) := ⟨‖lift x‖⁻¹ • lift x, by
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (lift_pos x)),inv_mul_cancel₀ (lift_pos x).ne']⟩

lemma direction_norm (x : E) : ‖(direction x).val‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using (direction x).property

lemma lift_add (x y : E) : lift (x+y) = lift x + horizontal y := by
  ext i
  cases i using Fin.cases <;> simp [lift,horizontal]

variable (p : ApexSection.V k) (e : Frame (direction p).val)

def chart : E →ₗ[ℝ] E := (projection e (direction_norm p)).comp horizontal

/-- The horizontal subspace misses the axis, so the projected simplex
continues to have full affine dimension, even for distant apexes. -/
lemma chart_injective : Function.Injective (chart p e) := by
  intro x y h
  have hm : projection e (direction_norm p) (horizontal (x-y)) = 0 := by
    change chart p e (x-y) = 0
    rw [map_sub,h,sub_self]
  have hh := congrArg (embed e) hm
  change embed e (trans e (direction_norm p) _) = _ at hh
  rw [embed_trans,embed_zero,sub_eq_zero] at hh
  have h₀ := congrArg (fun u : F => u 0) hh
  change (0:ℝ) = ⟪(direction p).val,horizontal (x-y)⟫ * (‖lift p‖⁻¹ * 1) at h₀
  have hc := (mul_eq_zero.mp h₀.symm).resolve_right (mul_ne_zero (inv_ne_zero (lift_pos p).ne') one_ne_zero)
  rw [hc,zero_smul] at hh
  apply sub_eq_zero.mp
  ext j
  exact congrArg (fun u : F => u j.succ) hh

lemma projection_lift : projection e (direction_norm p) (lift p) = 0 := by
  have h : projection e (direction_norm p) (direction p).val = 0 := by
    apply embed_injective e
    change embed e (trans e (direction_norm p) _) = _
    rw [embed_trans,real_inner_self_eq_norm_sq,direction_norm,one_pow,one_smul,sub_self,embed_zero]
  change projection e (direction_norm p) (‖lift p‖⁻¹ • lift p) = 0 at h
  rw [map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (lift_pos p).ne')

/-- A single linear chart works simultaneously for every labeled cone. -/
theorem direction_in_cone (x : ι → E) (i : ι) {y : E} (h : y ∈ ballCone x i p) :
    projection e (direction_norm p) (direction y).val ∈ ballCone (chart p e ∘ x) i 0 := by
  obtain ⟨t,ht,he⟩ := h
  change projection e (direction_norm p) (‖lift y‖⁻¹ • lift y) ∈ _
  rw [map_smul]
  apply cone_smul _ _ (inv_pos.mpr (lift_pos y))
  refine ⟨t,ht,?_⟩
  rw [he,lift_add,map_add,projection_lift]
  change 0 + chart p e (∑ j, t j • (x j - x i)) = _
  simp only [map_sum,map_smul,map_sub,Function.comp_apply]

end PachSelection.LiftBound
