module

public import FaceMatchingAverage
public import FaceCornerGrid
public import FaceTriangleCap

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open FacetWeights Finset Orthant Orthant.Matching Orthant.Disphenoid
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

lemma passes_box (hN : 26 ≤ n+2) (hm : T.weights.M ≤ 6.16*s n)
    (hcap : ∀ i j k, i ≠ j → k ≠ i → k ≠ j →
      T.weights.x i j + T.weights.x i k + T.weights.x j k ≤ 0.1575+5.4*s n)
    {I : Finset ι} {i j k l : ι} (h : Quad I i j k l) (hp : T.weights.Passes i j k l) :
    Box (s n) (T.weights.x i j) (T.weights.x k l) (T.weights.x i k)
      (T.weights.x j l) (T.weights.x i l) (T.weights.x j k) := by
  have hs : s n ≤ 0.04 := by
    have hn : 25 ≤ (n:ℝ)+1 := by exact_mod_cast (show 25 ≤ n+1 by omega)
    rw [s,div_le_iff₀ (by positivity)]; linarith
  obtain ⟨t,ht,_,hr,_⟩ := hp
  unfold rawFour at hr
  have h₁ := hcap i j k h.hij h.hki h.hkj
  have h₂ := hcap i j l h.hij h.hli h.hlj
  have h₃ := hcap i k l h.hki.symm h.hli h.hlk
  have h₄ := hcap j k l h.hkj.symm h.hlj h.hlk
  refine ⟨by unfold s; positivity,hs,by linarith only [ht,hr],
    (edge_le _ h.hij).trans hm,(edge_le _ h.hlk.symm).trans hm,(edge_le _ h.hki.symm).trans hm,
    (edge_le _ h.hlj.symm).trans hm,(edge_le _ h.hli.symm).trans hm,(edge_le _ h.hkj.symm).trans hm,
    ?_,?_,?_⟩
  all_goals rw [abs_le]; constructor <;> linarith only [h₁,h₂,h₃,h₄,hr,hs,ht]

/-- After localization and the three-to-four cut, the remaining inputs are
strictly scalar. No pair-comparison assumption on orthant probabilities. -/
theorem four_of_scalar_tests (hN : 26 ≤ n+2) (hne : ¬T.Regular)
    (hm : T.weights.M ≤ 6.16*s n)
    (hcut : ∀ I : Finset ι, I.card = 3 → ∃ j ∉ I,
      T.weights.angle (insert j I) ≤ 5/9 * T.weights.angle I)
    (hd : DeltaTest) (ht : NegativeTest) {N : ℕ} (hp : 0 < N) {m : ℕ → ℝ} (hg : Grid N m) :
    ∃ I : Finset ι, I.card = 4 ∧ T.internalAngle I < regularAngle I := by
  by_cases hw : ∀ I : Finset ι, I.card = 4 → regularAngle I ≤ T.weights.angle I
  · have cap := (T.triangle_caps_26 hN hcut hw).2
    apply T.four_of_matching_endpoint hN hne hm
    · intro I i j k l h hpass
      apply Matching.average hd ht h (T.passes_box hN hm cap h hpass)
      exact ⟨T.weights.covariance_symm,by simp [covariance],ite_eq_right h.hij,ite_eq_right h.hlk.symm,
        ite_eq_right h.hki.symm,ite_eq_right h.hlj.symm,ite_eq_right h.hli.symm,ite_eq_right h.hkj.symm⟩
    intro I i j k l h t ht₀ ht₁
    have hs : s n ≤ 0.04 := by
      have hn : 25 ≤ (n:ℝ)+1 := by exact_mod_cast (show 25 ≤ n+1 by omega)
      rw [s,div_le_iff₀ (by positivity)]; linarith
    exact of_mesh h hs ht₀ ht₁ (mesh_of_grid (by unfold s; positivity) hs ht₀ ht₁ hp hg)
  push Not at hw
  obtain ⟨I,hI,h⟩ := hw
  exact ⟨I,hI,(T.internalAngle_eq I).trans_lt h⟩

end PachSelection.FacetSimplex
