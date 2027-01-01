module

public import FaceStarRadial
public import FaceCutTransfer

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star.Axes
open Spherical FacetSimplex _root_.PachSelection.Orthant.Localization PolarComparison ApexSection MeasureTheory Real WithLp Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ} {i j k l : Fin (n+2)} {P : Model} (A : Axes P)

lemma shortfall_path (h : Distinct i j k l) (v : ThreeVec) {d : ℝ} (hd : d*d+v ⬝ᵥ v = 1)
    (T : TripleChart {i,j,k} (A.triple i j)) :
    let w : Space := toLp 2 (-v)
    let L := T.axis w
    let c := ⟪w,T.z⟫
    (fun t => ratio {i,j,k,l} (segment (A.cov i j l 0 1) (A.cov i j l v d) t)) =ᶠ[𝓝 (0:ℝ)]
      fun t => 16*(5/9*chance {i,j,k} (A.triple i j)+cutScale*(∫ y in simplex (shape T.L), loss L c (gain v t) y)) := by
  let w : Space := toLp 2 (-v)
  filter_upwards [residual_pos v] with t ht
  have he := T.noise_test (fun r _ => A.triple_diag i j r) w (gain v t)
  rw [cut_shortfall] at he
  rw [A.ratio_path h v hd ht,independent_cdf _ _ _ _ ht,← he]
  change 16*(chance {i,j,k} (A.triple i j)-(∫ x, success (gain v t*(w.ofLp ⬝ᵥ x))*
    mask {i,j,k} (A.triple i j) x ∂iid (Fin 3))) = _
  ring

lemma centered (h : Distinct i j k l) (v : ThreeVec) {d : ℝ} (hd : d*d+v ⬝ᵥ v = 1)
    (T : TripleChart {i,j,k} (A.triple i j))
    (hs : HasDerivAt (fun t => ratio {i,j,k,l} (segment (A.cov i j l 0 1) (A.cov i j l v d) t)) 0 0) :
    (-v) ⬝ᵥ cutCentroid {i,j,k} (A.triple i j) = 0 := by
  let w : Space := toLp 2 (-v)
  have he := A.shortfall_path h v hd T
  have h₁ := (((response_gain (shape_compact T.L) (T.axis w) ⟪w,T.z⟫ v).const_mul cutScale).const_add
    (5/9*chance {i,j,k} (A.triple i j))).const_mul 16
  have hz := (hs.congr_of_eventuallyEq he.symm).unique h₁
  have ht := T.pair_test (fun r _ => A.triple_diag i j r) w
  have hm := (mul_eq_zero.mp hz.symm).resolve_left (by norm_num)
  have hc := (mul_eq_zero.mp hm).resolve_left cutScale_pos.ne'
  have hp := (mul_eq_zero.mp hc).resolve_left (by exact neg_ne_zero.mpr (by positivity))
  rw [hp,mul_zero] at ht
  exact ht

end PachSelection.Orthant.Star.Axes
