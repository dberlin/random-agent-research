module

public import FaceStarEnclosure
public import FaceTriangleCap

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open FacetWeights Orthant Orthant.Star Real Finset

variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- The missing geometric input after the finite calculations: a star
with a balanced projection and a retention comparison on a genuine
four-set. No lower bound for the *model* probability is presumed. -/
def LargeStar : Prop :=
  let M := T.weights.M
  6.16*s n ≤ M → M ≤ 0.374 →
  (∀ i j k, i ≠ j → k ≠ i → k ≠ j →
    T.weights.x i j + T.weights.x i k + T.weights.x j k ≤ 0.1575+5.4*s n) →
  ∃ I : Finset ι, I.card = 4 ∧ ∃ w x y z : ℝ, 0 ≤ w ∧ w ≤ M ∧ Star.Admissible (model M w) x y z ∧
    let q := (model M w).q x y z
    M^2*q < 0.465 → T.weights.angle I ≤
      (1/2+0.017*(M*√(q/(1-M^2*q)))^3)*(1/8-arcsin M/(4*π))

theorem max_of_star (hN : 26 ≤ n+2) (grid : Star.Mesh) (hstar : T.LargeStar)
    (hcut : ∀ I : Finset ι, I.card = 3 → ∃ j ∉ I,
      T.weights.angle (insert j I) ≤ 5/9*T.weights.angle I)
    (hno : ∀ I : Finset ι, I.card = 4 → regularAngle I ≤ T.weights.angle I) : T.weights.M < 6.16*s n := by
  have hs : s n ≤ 0.04 := by
    have hn : 25 ≤ (n:ℝ)+1 := by exact_mod_cast (show 25 ≤ n+1 by omega)
    rw [s,div_le_iff₀ (by positivity)]; linarith
  obtain ⟨hM,ht⟩ := T.triangle_caps_26 hN hcut hno
  have hm : T.weights.M ≤ 0.374 := by linarith only [hM,hs]
  by_contra! h
  obtain ⟨I,hI,w,x,y,z,hw,hw',ha,hv⟩ := hstar h hm ht
  have hr := regular_deficit_26 hN hI
  unfold deficit at hr
  have he := cap_of_model grid (by unfold s; positivity) hs hm hr
    (fun _ => ⟨w,x,y,z,hw,hw',ha,fun hq => (hno I hI).trans (hv hq)⟩)
  exact h.not_gt he

end PachSelection.FacetSimplex
