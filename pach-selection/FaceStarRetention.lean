module

public import FaceStarDecrease
public import FaceStarGeometry
public import FaceCutMean

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star
open Real Spherical FacetSimplex Finset Matrix MeasureTheory

variable {ι : Type} [DecidableEq ι] {i j k l : ι}

lemma Axes.chance_triangle {M w : ℝ} (A : Axes (model M w)) (h : Distinct i j k l) :
    chance {i,j,k} (A.triple i j) = 1/8-arcsin M/(4*π) := by
  have hp := positive_of_solve (A.triple_solve h)
  have hh := triple_identity (plackett ι) h.ij h.ki h.kj hp
  obtain ⟨h₁,h₂,h₃⟩ := A.triple_eq h
  have hd (r : ι) : Spherical.gram (A.triple i j) r r = 1 := by
    unfold Spherical.gram Axes.triple
    split_ifs
    · exact A.first_unit
    · exact A.second_unit
    exact A.third_unit
  have hs (a b : ι) : Spherical.gram (A.triple i j) a b = Spherical.gram (A.triple i j) b a := dotProduct_comm _ _
  specialize hh hd hs
  have ha : Spherical.gram (A.triple i j) i j = -M := by rw [Spherical.gram,h₁,h₂]; exact A.pair₁₂
  have hb : Spherical.gram (A.triple i j) i k = -w := by rw [Spherical.gram,h₁,h₃]; exact A.pair₁₃
  have hc : Spherical.gram (A.triple i j) j k = w := by rw [Spherical.gram,h₂,h₃]; exact A.pair₂₃
  rw [ha,hb,hc,arcsin_neg,arcsin_neg] at hh
  rw [chance_eq _ hp rfl]
  field_simp
  linarith only [hh]

/-- The cubic retention comparison on a three-dimensional cone. `v` can
vanish, and the projection is centered using exactly the model gradient. -/
def Retention (n : ℕ) : Prop :=
  ∀ {i j k l : Fin (n+2)}, Distinct i j k l →
  ∀ {M w : ℝ}, 0 < M → M ≤ 0.374 → 0 ≤ w → w ≤ M → ∀ (A : Axes (model M w)) (x y z : ℝ),
    let P := model M w
    P.a*x+P.b*y+P.c*z = 0 → M^2*P.q x y z < 0.465 →
    independentCut {i,j,k} (A.triple i j) (A.shift x y z) (Axes.noise (P := P) x y z) ≤
      (1/2+0.017*(M*√(P.q x y z/(1-M^2*P.q x y z)))^3)*chance {i,j,k} (A.triple i j)

end PachSelection.Orthant.Star

namespace PachSelection.FacetSimplex
open Orthant Orthant.Star FacetWeights

theorem star_comparison_of_retention {n : ℕ} (T : FacetSimplex n) (hn : 4 < n+2) (hr : Retention n) :
    T.StarComparison := by
  dsimp only [StarComparison]
  intro i j k l hij hki hkj hli hlj hlk hm he w x y z hw habs hx hy hz hcent hq
  have h : Distinct i j k l := ⟨hij,hki,hkj,hli,hlj,hlk⟩
  have h₀ := (abs_nonneg _).trans habs
  have h₁ : w ≤ T.weights.M := hw.symm.trans_le (edge_le _ hki.symm)
  obtain ⟨A⟩ := exists_axes (P := model T.weights.M w) h₀ h₁ hm
  have ha := T.angle_model h hn A hq he hw habs hx hy hz
  have hb := hr h T.weights.M_pos hm h₀ h₁ A x y z hcent hq
  rw [A.chance_triangle h] at hb
  exact ha.trans hb

end PachSelection.FacetSimplex
