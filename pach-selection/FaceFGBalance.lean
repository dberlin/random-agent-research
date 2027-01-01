module

public import FaceFGCenter
public import FaceFGWeak

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open MeasureTheory Set Real Metric
open scoped RealInnerProductSpace

def project (z n : Plane) : Test := ⟨fun x => ⟪n,x-z⟫,by fun_prop⟩

def deviation (z n : Plane) : Test := ⟨fun x => |⟪n,x-z⟫|,by fun_prop⟩

def Balanced (f : Test) (p q r : Law) (z n : Plane) (a : ℝ) : Prop :=
  (∀ g, a*q g+(1-a)*r g = p g) ∧ a*q f = (1-a)*r f ∧ p (project z n) = 0 ∧
    p (deviation z n) = a*q (project z n)-(1-a)*r (project z n)

lemma pole_unit (θ : ℝ) : pole θ ∈ sphere (0 : Plane) 1 := by
  rw [mem_sphere,dist_zero_right]
  have h : ‖pole θ‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs]
    exact cos_sq_add_sin_sq θ
  nlinarith only [h,norm_nonneg (pole θ)]

variable {K : Set Plane} (B : Body K)

lemma piece_mix {z : Plane} (hz : z ∈ interior B.domain) (θ : ℝ) (g : Test) :
    volume.real (piece B hz θ).domain/volume.real B.domain*(piece B hz θ).law g =
      cut B z g θ/volume.real B.domain := by
  rw [piece_law]
  have hn := (piece B hz θ).pos.ne'
  have hm := B.pos.ne'
  field_simp

lemma piece_deviation {z : Plane} (hz : z ∈ interior B.domain) (θ : ℝ) :
    (piece B hz θ).law (deviation z (pole θ)) = (piece B hz θ).law (project z (pole θ)) ∧
    (piece B hz (θ+π)).law (deviation z (pole θ)) = -(piece B hz (θ+π)).law (project z (pole θ)) := by
  constructor
  · unfold Body.law
    congr 1
    apply setIntegral_congr_fun (piece B hz θ).compact.measurableSet
    intro x hx
    exact abs_of_nonneg (show 0 ≤ ⟪pole θ,x-z⟫ from hx.2)
  unfold Body.law
  rw [← neg_div,← integral_neg]
  congr 1
  apply setIntegral_congr_fun (piece B hz (θ+π)).compact.measurableSet
  intro x hx
  have h : 0 ≤ side z (θ+π) x := hx.2
  rw [side_flip] at h
  exact abs_of_nonpos (show ⟪pole θ,x-z⟫ ≤ 0 from neg_nonneg.mp h)

theorem Body.balanced (f : Test) : ∃ q ∈ family K, ∃ r ∈ family K, ∃ z ∈ K,
    ∃ n ∈ sphere (0 : Plane) 1, ∃ a ∈ Icc (0:ℝ) 1, Balanced f B.law q r z n a := by
  obtain ⟨z,hz,hc⟩ := B.center
  obtain ⟨θ,hh⟩ := cut_balanced B z f
  let U := piece B hz θ
  let V := piece B hz (θ+π)
  let a := volume.real U.domain/volume.real B.domain
  have ha : 0 < a := div_pos U.pos B.pos
  have he : 1-a = volume.real V.domain/volume.real B.domain := by
    apply sub_eq_iff_eq_add.mpr
    unfold a
    rw [add_comm,← add_div,show volume.real U.domain+volume.real V.domain = _ from piece_mass B hz θ,
      div_self B.pos.ne']
  have hb : 0 < 1-a := he.symm ▸ div_pos V.pos B.pos
  have hsum (g : Test) : a*U.law g+(1-a)*V.law g = B.law g := by
    rw [he]
    unfold a U V
    rw [piece_mix,piece_mix,← add_div,cut_add]; rfl
  refine ⟨U.law,U.mem,V.law,V.mem,z,B.inside (interior_subset hz),pole θ,pole_unit θ,
    a,⟨ha.le,by linarith only [hb]⟩,hsum,?_,hc θ,?_⟩
  · rw [he]; unfold a U V; rw [piece_mix,piece_mix,hh]
  have hd := piece_deviation B hz θ
  rw [← hsum]
  unfold U V
  rw [hd.1,hd.2,mul_neg,← sub_eq_add_neg]

end PachSelection.Orthant.NeedleSelection
