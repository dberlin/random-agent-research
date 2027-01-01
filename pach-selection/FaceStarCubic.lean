module

public import FaceStarCenter
public import FaceStarRetention

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star
open Real _root_.PachSelection.Orthant.Localization FacetSimplex Spherical MeasureTheory Matrix

/-- Centered cubic retention, parametrized by the actual linear form so
that the zero-projection case does not need an arbitrary direction. -/
def CubicMean (ι : Type) : Prop :=
  ∀ (I : Finset ι) (r : ι → ThreeVec), I.card = 3 →
    (∀ i ∈ I, r i ⬝ᵥ r i = 1) →
    (∀ z : ι → ℝ, ∃ x : ThreeVec, ∀ i ∈ I, r i ⬝ᵥ x = z i) →
    ∀ v : ThreeVec, v ⬝ᵥ cutCentroid I r = 0 → ∀ u : ℝ, 0 ≤ u →
    (1/2-0.017*(u*√(v ⬝ᵥ v))^3)*chance I r ≤
      ∫ x, success (u*(v ⬝ᵥ x))*mask I r x ∂iid (Fin 3)

theorem retention_of_cubic {n : ℕ} (h : CubicMean (Fin (n+2))) : Retention n := by
  intro i j k l hd M w hM hm hw hw' A x y z
  dsimp only
  intro he hq
  let P := model M w
  let v := A.shift x y z
  let d := Axes.noise (P := P) x y z
  have hpos : 0 < 1-M^2*P.q x y z := by unfold P; linarith only [hq]
  have h₀ : 0 < d := Real.sqrt_pos.mpr hpos
  have h₁ : v ⬝ᵥ v = M^2*P.q x y z := A.shift_norm x y z
  have h₂ : d*d+v ⬝ᵥ v = 1 := by
    rw [← sq,h₁,show d^2 = 1-M^2*P.q x y z from sq_sqrt hpos.le,sub_add_cancel]
  have h₃ : ({i,j,k} : Finset (Fin (n+2))).card = 3 := by simp [hd.ij,hd.ki.symm,hd.kj.symm]
  obtain ⟨T⟩ := chart_exists h₃ (A.triple_solve hd)
  have hc := A.centered hd v h₂ T (A.stationary hd hm hw hw' he hq)
  have ht := h _ _ h₃ (fun r _ => A.triple_diag i j r) (A.triple_solve hd) _ hc (1/d) (by positivity)
  have h₄ : 1/d*√((-v) ⬝ᵥ (-v)) = M*√(P.q x y z/(1-M^2*P.q x y z)) := by
    rw [neg_dotProduct,dotProduct_neg,neg_neg,h₁,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hM.le,
      Real.sqrt_div' _ hpos.le]
    change 1/d*(M*√(P.q x y z)) = M*(√(P.q x y z)/d)
    ring
  rw [h₄] at ht
  have h₅ := independent_cdf {i,j,k} (A.triple i j) v 1 h₀
  rw [one_smul] at h₅
  rw [h₅]
  change _ ≤ (1/2+0.017*(M*√(P.q x y z/(1-M^2*P.q x y z)))^3)*_
  linarith only [ht]

end PachSelection.Orthant.Star
