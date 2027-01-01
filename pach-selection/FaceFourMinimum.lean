module

public import FaceFourCombined
public import FaceNonobtuseMinimum

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Orthant FacetWeights

theorem four_minimum_of_mesh {n : ℕ} (T : FacetSimplex n) (hN : 26 ≤ n+2) (grid : Star.Mesh) :
    let hqn : 4 ≤ n := by omega
    T.minimumAngle hqn ≤ benchmark hqn ∧ (T.minimumAngle hqn = benchmark hqn ↔ T.Regular) := by
  let hqn : 4 ≤ n := by omega
  by_cases h : T.Regular
  · exact ⟨(T.minimum_regular hqn h).le,⟨fun _ => h,T.minimum_regular hqn⟩⟩
  obtain ⟨I,hI,ht⟩ := T.four_of_mesh hN h grid
  have hs : T.minimumAngle hqn < benchmark hqn := by
    rw [benchmark_eq hqn hI]
    exact (T.minimum_le hqn hI).trans_lt ht
  exact ⟨hs.le,⟨fun e => (hs.ne e).elim,T.minimum_regular hqn⟩⟩

end PachSelection.FacetSimplex
