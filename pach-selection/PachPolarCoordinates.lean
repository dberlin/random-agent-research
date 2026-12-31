module

public import PachPolarVolume
public import PachSelection
import all PachPolar

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection Finset Real
open scoped RealInnerProductSpace Pointwise
variable {m : ℕ} {z : V (m+1)}
local notation "ι" => Fin (m+1)

abbrev Cone (m : ℕ) := PointedCone ℝ (V (m+1))

def dual (C : Cone m) : Cone m := PointedCone.dual (innerₗ (V (m+1))) C

def tips (e : Frame z) (L : Change m) (i : ι) := z+embed e (shape L i)

def base (e : Frame z) (L : Change m) := (fun y => z+embed e y) '' simplex (shape L)

lemma base_vertex (e : Frame z) (L : Change m) (i : ι) : tips e L i ∈ base e L := by
  refine ⟨shape L i,?_,rfl⟩
  rw [simplex_hull]
  exact subset_convexHull ℝ _ (Set.mem_range_self i)

lemma embed_inner (e : Frame z) (x y : V m) : ⟪embed e x,embed e y⟫ = ⟪x,y⟫ := e.inner_map_map x y

lemma lift_hull (e : Frame z) (L : Change m) :
    embed e '' simplex (shape L) = convexHull ℝ (Set.range fun i => embed e (shape L i)) := by
  let f := (ℝ ∙ z)ᗮ.subtype.comp e.toLinearEquiv.toLinearMap
  change f '' simplex (shape L) = convexHull ℝ (Set.range (f ∘ shape L))
  rw [simplex_hull,Set.range_comp,LinearMap.image_convexHull]

lemma opposite_base (hz : ‖z‖ = 1) (e : Frame z) (L : Change m) :
    (fun y => z-y) '' transversePolar z (embed e '' simplex (shape L)) = base e (opposite L) := by
  ext p
  constructor
  · rintro ⟨y,⟨hy,hh⟩,rfl⟩
    let u := trans e hz (-y)
    have hu : embed e u = -y := by simp [u,embed_trans,hy]
    refine ⟨u,(opposite_membership L u).mpr ?_,by change z + embed e u = z - y; rw [hu,sub_eq_add_neg]⟩
    intro x hx
    have h := hh (embed e x) ⟨x,hx,rfl⟩
    rw [← embed_inner e,hu,inner_neg_left]
    exact neg_le_neg h
  · rintro ⟨u,hu,rfl⟩
    refine ⟨-embed e u,⟨by rw [inner_neg_right,embed_orth,neg_zero],?_⟩,by change z - -embed e u = z + embed e u; rw [sub_neg_eq_add]⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [inner_neg_left,embed_inner]
    linarith only [(opposite_membership L u).mp hu x hx]

/-- In the original cone the *same* unit axis and transverse frame work
for the primal and positive dual. -/
theorem polar_coordinates (v : ι → V (m+1)) (hv : LinearIndependent ℝ v) :
    ∃ (z : V (m+1)) (_ : ‖z‖ = 1) (e : Frame z) (L : Change m),
      unitSection z (PointedCone.hull ℝ (Set.range v)) = base e L ∧
      unitSection z (dual (PointedCone.hull ℝ (Set.range v))) = base e (opposite L) := by
  obtain ⟨z,a,hz,hi,hc,ho,hp,hd⟩ := exists_polar_sections v hv
  let e := frame hz
  obtain ⟨L,hL⟩ := realizes hz e a hi hc fun i => ho _ (subset_convexHull ℝ _ (Set.mem_range_self i))
  have hs : embed e '' simplex (shape L) = convexHull ℝ (Set.range a) := by
    rw [lift_hull,show (fun i => embed e (shape L i)) = a from funext hL]
  refine ⟨z,hz,e,L,?_,?_⟩
  · rw [hp,← hs,Set.image_image]; rfl
  · rw [dual,hd,← hs,opposite_base hz]

def generated (e : Frame z) (L : Change m) := PointedCone.hull ℝ (Set.range (tips e L))

lemma generated_sections (hz : ‖z‖ = 1) (e : Frame z) (L : Change m) :
    unitSection z (generated e L) = base e L ∧
    unitSection z (dual (generated e L)) = base e (opposite L) := by
  have he : base e L = convexHull ℝ (Set.range (tips e L)) := by
    have h : base e L = (fun x => z+x) '' (embed e '' simplex (shape L)) := by
      rw [Set.image_image]; rfl
    rw [h,lift_hull]
    change z +ᵥ convexHull ℝ (Set.range fun i => embed e (shape L i)) = _
    rw [← convexHull_vadd]
    exact congrArg (convexHull ℝ) (Set.range_comp (fun x => z+x) (fun i => embed e (shape L i))).symm
  constructor
  · rw [generated,unitSection_hull,he]
    rintro _ ⟨i,rfl⟩
    rw [tips,inner_add_right,embed_orth,real_inner_self_eq_norm_sq,hz,one_pow,add_zero]
  · have hh : PointedCone.hull ℝ ((fun x => z+x) '' (embed e '' simplex (shape L))) = generated e L := by
      rw [Set.image_image]
      change PointedCone.hull ℝ (base e L) = _
      rw [he,generated]
      apply le_antisymm <;> apply Submodule.span_le.mpr
      · exact convexHull_min PointedCone.subset_hull (PointedCone.convex _)
      · exact (subset_convexHull ℝ _).trans PointedCone.subset_hull
    rw [← hh,dual,unitSection_dual_hull hz,opposite_base hz]
    rintro _ ⟨x,_,rfl⟩
    exact embed_orth e x

end PachSelection.PolarComparison
