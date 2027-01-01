module

public import Mathlib

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set

variable {X : Type*}

def feasible (S : Set (X → ℝ)) (f : X) := {m ∈ S | 0 ≤ m f}

/-- A constrained maximizer can be chosen indecomposable even when the
compact family of moment functionals is not itself convex. -/
theorem extreme_max {S : Set (X → ℝ)} (hs : IsCompact S) (f g : X)
    {m : X → ℝ} (hm : m ∈ S) (hf : 0 ≤ m f) :
    ∃ p ∈ (feasible S f).extremePoints ℝ, m g ≤ p g := by
  let D := feasible S f
  have hd : IsCompact D := hs.inter_right (isClosed_le continuous_const (continuous_apply f))
  have hm' : m ∈ D := ⟨hm,hf⟩
  obtain ⟨q,hq,hmax⟩ := hd.exists_isMaxOn ⟨m,hm'⟩ (continuous_apply g).continuousOn
  let F := {p ∈ D | p g = q g}
  have hc : IsCompact F := hd.inter_right (isClosed_eq (continuous_apply g) continuous_const)
  obtain ⟨p,hp⟩ := hc.extremePoints_nonempty ⟨q,hq,rfl⟩
  have hv : p g = q g := hp.1.2
  refine ⟨p,⟨hp.1.1,?_⟩,(show m g ≤ q g from hmax hm').trans_eq hv.symm⟩
  intro x hx y hy hxy
  obtain ⟨a,b,ha,hb,hab,he⟩ := hxy
  have h₁ : x g ≤ q g := hmax hx
  have h₂ : y g ≤ q g := hmax hy
  have h₃ : a*x g+b*y g = q g := (congrFun he g).trans hv
  have h₄ : a*q g+b*q g = q g := by rw [← add_mul,hab,one_mul]
  have hx' : x g = q g := by
    by_contra hn
    linarith only [h₃,h₄,mul_lt_mul_of_pos_left (h₁.lt_of_ne hn) ha,mul_le_mul_of_nonneg_left h₂ hb.le]
  have hy' : y g = q g := by
    by_contra hn
    linarith only [h₃,h₄,mul_lt_mul_of_pos_left (h₂.lt_of_ne hn) hb,mul_le_mul_of_nonneg_left h₁ ha.le]
  exact hp.2 ⟨hx,hx'⟩ ⟨hy,hy'⟩ ⟨a,b,ha,hb,hab,he⟩

theorem split_impossible {S : Set (X → ℝ)} {f : X} {p q r : X → ℝ}
    (hp : p ∈ (feasible S f).extremePoints ℝ) (hq : q ∈ S) (hr : r ∈ S)
    (hq' : 0 ≤ q f) (hr' : 0 ≤ r f) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1)
    (he : ∀ x, a*q x+b*r x = p x) (g : X) : q g = r g := by
  have h : p ∈ openSegment ℝ q r := ⟨a,b,ha,hb,hab,funext he⟩
  have hh := (mem_extremePoints.mp hp).2 q ⟨hq,hq'⟩ r ⟨hr,hr'⟩ h
  rw [hh.1,hh.2]

end PachSelection.Orthant.NeedleSelection
