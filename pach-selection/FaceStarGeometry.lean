module

public import FaceStarWitness
public import FaceStarOutside

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Orthant Orthant.Star FacetWeights Finset Real
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- The analytic four-coordinate comparison. The model has the same
largest edge, its two incident entries are `w, -w`, and the three outside
entries are coordinatewise lower bounds for the original outside edges. -/
def StarComparison : Prop :=
  let F := T.weights
  let M := F.M
  ∀ i j k l, i ≠ j → k ≠ i → k ≠ j → l ≠ i → l ≠ j → l ≠ k →
    M ≤ 0.374 → F.x i j = M →
    ∀ w x y z : ℝ, F.x i k = w → |F.x j k| ≤ w →
      M*x ≤ F.x i l → M*y ≤ F.x j l → M*z ≤ F.x k l →
      let P := model M w
      P.a*x+P.b*y+P.c*z = 0 → M^2*P.q x y z < 0.465 →
      F.angle {i,j,k,l} ≤ (1/2+0.017*(M*√(P.q x y z/(1-M^2*P.q x y z)))^3)*(1/8-arcsin M/(4*π))

theorem large_star_of_comparison (hN : 26 ≤ n+2) (hc : T.StarComparison) : T.LargeStar := by
  dsimp only [LargeStar]
  intro hL hm ht
  let F := T.weights
  obtain ⟨i,j,k,hij,hki,hkj,he,habs⟩ := F.selected_triangle (by omega) (T.max_lt_one (by omega)).le
  let w := F.x i k
  have hw : 0 ≤ w := (abs_nonneg _).trans habs
  have hw' : w ≤ F.M := edge_le F.x hki.symm
  let P := model F.M w
  have hg : Gradient P := gradient hm hw hw'
  obtain ⟨l,hl,hs⟩ := T.outside_star hij hki hkj hg rfl
  simp only [mem_insert,mem_singleton,not_or] at hl
  change l ≠ i ∧ l ≠ j ∧ l ≠ k at hl
  obtain ⟨hli,hlj,hlk⟩ := hl
  obtain ⟨x,y,z,hx,hy,hz,hx',hy',hz',hcent⟩ := balance_outside hg F.M_pos
    (edge_le F.x hli.symm) (edge_le F.x hlj.symm) (edge_le F.x hlk.symm) hs
  have hscale : s n ≤ 0.04 := by
    have hn : 25 ≤ (n:ℝ)+1 := by exact_mod_cast (show 25 ≤ n+1 by omega)
    rw [s,div_le_iff₀ (by positivity)]; linarith
  have hmin : s n ≤ min 0.04 (F.M/6.16) := le_min hscale ((le_div_iff₀ (by norm_num : (0:ℝ) < 6.16)).mpr
    (by rw [mul_comm]; exact hL))
  have h₁ : -w ≤ F.x j k := (abs_le.mp habs).1
  have h₂ : F.x j k+F.x j l+F.x k l ≤ 0.1575+5.4*s n := ht j k l hkj.symm hlj hlk
  have h₃ : w+F.x i l+F.x k l ≤ 0.1575+5.4*s n := ht i k l hki.symm hli hlk
  have h₄ : F.M+F.x i l+F.x j l ≤ 0.1575+5.4*s n := by rw [← he]; exact ht i j l hij hli hlj
  change F.M*x ≤ F.x i l at hx
  change F.M*y ≤ F.x j l at hy
  change F.M*z ≤ F.x k l at hz
  refine ⟨{i,j,k,l},by simp [hij,hki.symm,hkj.symm,hli.symm,hlj.symm,hlk.symm],w,x,y,z,hw,hw',
    ⟨hx',hy',hz',hcent,?_,?_,?_⟩,hc i j k l hij hki hkj hli hlj hlk hm he w x y z rfl habs hx hy hz hcent⟩
  · change F.M*(y+z)-w ≤ 0.1575+5.4*min 0.04 (F.M/6.16)
    linarith only [hy,hz,h₁,h₂,hmin]
  · change F.M*(x+z)+w ≤ 0.1575+5.4*min 0.04 (F.M/6.16)
    linarith only [hx,hz,h₃,hmin]
  change F.M*(x+y)+F.M ≤ 0.1575+5.4*min 0.04 (F.M/6.16)
  linarith only [hx,hy,h₄,hmin]

end PachSelection.FacetSimplex
