module
public import Polytope
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Algebra.Group.Pointwise.Set.Finite
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section
namespace CutSeparators
open scoped Pointwise

abbrev Space := ℝ × ℝ × ℝ

def Aff.point (v : Aff) : Space := (v.a,v.b,v.c)
private def coords (x : Space) : Aff := ⟨x.1,x.2.1,x.2.2⟩

namespace Expr

/-- Evaluate the tree as an actual subset of three-dimensional space. -/
def polytope : Expr → Set Space
  | leaf v => {v.point}
  | plus l r => l.polytope + r.polytope
  | min l r => convexHull ℝ (l.polytope ∪ r.polytope)

private def points (e : Expr) : Set Space := Aff.point '' {v | e.Gen v}

private theorem hull (e : Expr) : e.points.Finite ∧ e.polytope = convexHull ℝ e.points := by
  induction e with
  | leaf v =>
    have h : (leaf v).points = {v.point} := by
      ext x
      simp [points,Gen]
    rw [h,polytope,convexHull_singleton]
    exact ⟨Set.finite_singleton _,rfl⟩
  | plus l r il ir =>
    have h : (l.plus r).points = l.points + r.points := by
      ext x
      rw [Set.mem_add]
      constructor
      · rintro ⟨_,⟨a,b,ha,hb,rfl⟩,rfl⟩
        exact ⟨a.point,⟨a,ha,rfl⟩,b.point,⟨b,hb,rfl⟩,rfl⟩
      · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
        exact ⟨a+b,⟨a,b,ha,hb,rfl⟩,rfl⟩
    rw [h,polytope,il.2,ir.2,convexHull_add]
    exact ⟨il.1.add ir.1,rfl⟩
  | min l r il ir =>
    have h : (l.min r).points = l.points ∪ r.points := by
      change Aff.point '' ({v | l.Gen v} ∪ {v | r.Gen v}) = _
      exact Set.image_union _ _ _
    rw [h,polytope,il.2,ir.2,convexHull_convexHull_union_left,convexHull_convexHull_union_right]
    exact ⟨il.1.union ir.1,rfl⟩

private theorem exposed (e : Expr) {x : Space} (hx : x ∈ e.polytope.extremePoints ℝ) :
    e.Vertex (coords x) := by
  obtain ⟨fin,eq⟩ := hull e
  rw [eq] at hx
  have mem := extremePoints_convexHull_subset hx
  have out : x ∉ convexHull ℝ (e.points \ {x}) := by
    have h := ((convex_convexHull ℝ e.points).mem_extremePoints_iff_convex_sdiff.mp hx).2
    have sub : e.points \ {x} ⊆ convexHull ℝ e.points \ {x} :=
      fun _ hy => ⟨subset_convexHull ℝ _ hy.1,hy.2⟩
    exact fun hit => (convexHull_min sub h hit).2 rfl
  obtain ⟨f,u,lt,gt⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((fin.sdiff (t := {x})).isClosed_convexHull ℝ) out
  let a : Space := (1,0,0)
  let b : Space := (0,1,0)
  let c : Space := (0,0,1)
  let w : Aff := ⟨f a,f b,f c⟩
  have dot (v : Aff) : v.dot w = f v.point := by
    have dec : v.point = v.a • a + v.b • b + v.c • c := by
      ext <;> simp [Aff.point,a,b,c]
    rw [dec,map_add,map_add,map_smul,map_smul,map_smul]
    rfl
  refine ⟨?_,w,fun v hv ne => ?_⟩
  · obtain ⟨v,hv,rfl⟩ := mem
    exact hv
  · rw [dot,dot]
    apply lt.trans
    apply gt
    apply subset_convexHull ℝ
    exact ⟨⟨v,hv,rfl⟩,fun h => ne (congrArg coords (Set.mem_singleton_iff.mp h))⟩

/-- Theorem 1: the extreme points of the recursively evaluated polytope
    form a finite set with a polynomial cardinality bound. -/
theorem extreme_points_bound (e : Expr) :
    (e.polytope.extremePoints ℝ).Finite ∧
    (e.polytope.extremePoints ℝ).ncard ≤ 3 * (e.size^16 + 1)^32 := by
  have fin : (e.polytope.extremePoints ℝ).Finite := by
    rw [(hull e).2]
    exact (hull e).1.subset extremePoints_convexHull_subset
  let _ := fin.fintype
  refine ⟨fin,?_⟩
  rw [← Set.fintypeCard_eq_ncard]
  exact vertex_bound e (fun x : e.polytope.extremePoints ℝ => coords x.val)
    (fun _ _ h => Subtype.ext (congrArg Aff.point h)) (fun x => exposed e x.property)

#print axioms extreme_points_bound
end Expr
end CutSeparators
