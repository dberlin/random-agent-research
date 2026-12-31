module

public import BallShear

@[expose] public section
noncomputable section
namespace PachSelection.BallSection
open ApexSection PolarComparison MeasureTheory Submodule
open scoped Pointwise
variable {m : ℕ} {W : Submodule ℝ (V m)}

def average (x y : V m) : V m := (1/2:ℝ) • (x+y)

lemma chord {x y : V m} (h : x-y ∈ W) :
    x - average x (Wᗮ.reflection y) ∈ W := by
  have e : x - average x (Wᗮ.reflection y) = (1/2:ℝ) • ((x-y)+(y-Wᗮ.reflection y)) := by
    unfold average
    module
  rw [e]
  exact W.smul_mem _ (W.add_mem h (sub_reflection_mem W y))

lemma centered {x y : V m} {K : Set (V m)} (h : x-y ∈ W) (hx : x ∈ K) (hy : y ∈ K) :
    average x (Wᗮ.reflection y) ∈ steiner W K := by
  refine ⟨_,chord h,by rw [add_sub_cancel]; exact hx,?_⟩
  have z := reflection_mem_subspace_orthogonal_precomplement_eq_neg h
  rw [map_sub] at z
  have e : Wᗮ.reflection x = Wᗮ.reflection y - (x-y) := by rw [sub_eq_iff_eq_add.mp z]; abel
  have t : Wᗮ.reflection (average x (Wᗮ.reflection y)) +
      (x - average x (Wᗮ.reflection y)) = y := by
    unfold average
    rw [map_smul,map_add,reflection_reflection,e]
    module
  rw [t]
  exact hy

variable (v : Tuple m) (i j : Fin (m+1))

def line := ℝ ∙ (v i-v j)

def opposite (a : Fin (m+1)) := (line v i j)ᗮ.reflection (v (Equiv.swap i j a))

def mirror : Tuple m := fun a => average (v a) (opposite v i j a)

lemma on_chord (a : Fin (m+1)) : v a - v (Equiv.swap i j a) ∈ line v i j := by
  by_cases hi : a = i
  · subst a; rw [Equiv.swap_apply_left]; exact mem_span_singleton_self _
  by_cases hj : a = j
  · subst a
    rw [Equiv.swap_apply_right,← neg_sub]
    exact (line v i j).neg_mem (mem_span_singleton_self _)
  rw [Equiv.swap_apply_of_ne_of_ne hi hj,sub_self]
  exact (line v i j).zero_mem

lemma contained : simplex (mirror v i j) ⊆ steiner (line v i j) (simplex v) := by
  rw [simplex_hull,simplex_hull]
  apply convexHull_min
  · rintro _ ⟨a,rfl⟩
    exact centered (on_chord v i j a) (subset_convexHull ℝ _ (Set.mem_range_self a))
      (subset_convexHull ℝ _ (Set.mem_range_self _))
  exact steiner_convex _ (convex_convexHull _ _)

lemma fixed_edge : mirror v i j i - v i = mirror v i j j - v j := by
  have e : (line v i j)ᗮ.reflection (v i-v j) = -(v i-v j) :=
    reflection_orthogonalComplement_singleton_eq_neg _
  rw [map_sub] at e
  have t := sub_eq_iff_eq_add.mp e
  unfold mirror opposite average
  rw [Equiv.swap_apply_left,Equiv.swap_apply_right,t]
  module

lemma mirror_area (hne : v i ≠ v j) :
    volume.real (simplex (mirror v i j)) = volume.real (simplex v) := by
  apply same_volume _ (fixed_edge v i j) hne
  intro a
  rw [← neg_sub (v a) (mirror v i j a)]
  exact (line v i j).neg_mem (chord (on_chord v i j a))

end PachSelection.BallSection
