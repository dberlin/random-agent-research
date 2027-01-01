module

public import FaceFGAxis
public import FaceFGInterior

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set MeasureTheory Real Metric
open scoped RealInnerProductSpace

variable {K : Set Plane} {p : Law}

def path (x y : Plane) (t : ℝ) := (1-t) • x+t • y

def segmentLaw (w : Profile) (x y : Plane) : Law := fun g => integralProfile w (fun t => g (path x y t))

lemma law_dist_zero (hp : p ∈ family K) : p ⟨fun x => infDist x K,continuous_infDist_pt K⟩ = 0 := by
  let g : Test := ⟨fun x => infDist x K,continuous_infDist_pt K⟩
  have hc : IsClosed {q : Law | q g = 0} := isClosed_eq (continuous_apply _) continuous_const
  refine closure_minimal ?_ hc hp
  rintro _ ⟨B,rfl⟩
  change (∫ x in B.domain, infDist x K)/volume.real B.domain = 0
  rw [setIntegral_eq_zero_of_forall_eq_zero (fun x hx => infDist_zero_of_mem (B.inside hx)),zero_div]

lemma support_endpoints (hk : IsCompact K) (hn : K.Nonempty) {w : Profile} (hw : w ∈ normalized)
    {x y : Plane} (hp : segmentLaw w x y ∈ family K) : x ∈ K ∧ y ∈ K := by
  have hc : Continuous (path x y) := by unfold path; fun_prop
  have hs : Ioo (0:ℝ) 1 ⊆ (path x y) ⁻¹' K := by
    intro t ht
    apply (hk.isClosed.mem_iff_infDist_zero hn).mpr
    by_contra h
    have hh := integralProfile_pos hw ((continuous_infDist_pt K).comp hc) (fun _ => infDist_nonneg) ht
      (lt_of_le_of_ne infDist_nonneg (fun e => h e.symm))
    exact hh.ne' (law_dist_zero hp)
  have hh := closure_minimal hs (hk.isClosed.preimage hc)
  rw [closure_Ioo zero_ne_one] at hh
  have h₀ := hh (left_mem_Icc.mpr zero_le_one)
  have h₁ := hh (right_mem_Icc.mpr zero_le_one)
  simpa only [mem_preimage,path,sub_zero,sub_self,zero_smul,one_smul,zero_add,add_zero] using And.intro h₀ h₁

theorem segment_representation (hk : IsCompact K) (hp : p ∈ family K)
    {z n : Plane} (hz : z ∈ K) (hn : n ∈ sphere (0:Plane) 1) (hd : p (deviation z n) = 0) :
    ∃ x ∈ K, ∃ y ∈ K, ∃ w ∈ normalized, p = segmentLaw w x y := by
  obtain ⟨e,he,htr⟩ := transverse_axis hn
  obtain ⟨a,_,b,_,w,hw,hp'⟩ := axis_law_limit hk hp e he
  let x := recover e z n a
  let y := recover e z n b
  have hh : p = segmentLaw w x y := by
    funext g
    let f : C(ℝ,ℝ) := ⟨fun t => g (recover e z n t),g.continuous.comp (recover_cont _ _ _)⟩
    have hu : p g = p (axisTest e f) := by
      apply on_line hk hp hd
      intro r _ hr
      change g r = g (recover e z n (e r).1)
      rw [recover_line e htr hr]
    rw [hu,hp' f]
    change (∫ t in Ioo (0:ℝ) 1, w.val t*g (recover e z n (a+(b-a)*t))) = _
    simp_rw [recover_affine]
    rfl
  have hs := support_endpoints hk ⟨z,hz⟩ hw (show segmentLaw w x y ∈ family K from hh ▸ hp)
  exact ⟨x,hs.1,y,hs.2,w,hw,hh⟩

/-- Uniform planar localization to a concave density on a segment. This
intermediate result does not yet assert that the density is affine. -/
theorem concave_segment (hk : IsCompact K) (hv : Convex ℝ K) (hp : 0 < volume.real K)
    (f g : Test) (hf : 0 ≤ ∫ x in K, f x) :
    ∃ x ∈ K, ∃ y ∈ K, ∃ w ∈ normalized, 0 ≤ segmentLaw w x y f ∧
      (∫ x in K, g x)/volume.real K ≤ segmentLaw w x y g := by
  let B : Body K := ⟨K,hk,hv,Subset.rfl,hp⟩
  obtain ⟨p,he,hg⟩ := B.integral_extreme hk f g hf
  obtain ⟨z,hz,n,hn,hd⟩ := extreme_line hk he
  obtain ⟨x,hx,y,hy,w,hw,rfl⟩ := segment_representation hk he.1.1 hz hn hd
  exact ⟨x,hx,y,hy,w,hw,he.1.2,hg⟩

end PachSelection.Orthant.NeedleSelection
