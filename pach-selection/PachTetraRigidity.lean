module

public import PachRecoverRegular

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Orthant Real Finset
variable {u : Frame} {r : ℝ}

/-- Every positive minimizing covariance has all six distances equal to
the prescribed comparison length, without assuming minimizer regularity. -/
theorem positive_rigidity (hP : Plackett Index) (hr : r ∈ Set.Ioo (-(1:ℝ)/3) 1)
    (hm : Minimizes (arccos r) u) (hp : 0 < chance univ u) : gram u = gram (regular r) := by
  have hu := positive_minimizer_independent hP hr hm hp
  let a : Index := 0
  let b : Index := 1
  have hab : a ≠ b := by decide
  have hg (i j : Index) (hij : i ≠ j) : gram u i j = gram u a b :=
    recover_equal hu hm.1.1 (fun _ _ h => dual_equal hP hm hu h hab) hij hab
  have he (i j : Index) (hij : i ≠ j) : edge u i j = arccos (gram u a b) := congrArg arccos (hg i j hij)
  have h := all_active hP hm hu 0
  have hi : Function.Injective (Fin.succAbove (0 : Index)) := Fin.succAbove_right_injective
  rw [perimeter,he _ _ (hi.ne (by decide : (0:Fin 3) ≠ 1)),
    he _ _ (hi.ne (by decide : (0:Fin 3) ≠ 2)),he _ _ (hi.ne (by decide : (1:Fin 3) ≠ 2))] at h
  have h₁ := congrArg cos (show arccos (gram u a b) = arccos r by linarith only [h])
  rw [cos_arccos (gram_bounds hm.1.1 a b).1 (gram_bounds hm.1.1 a b).2,
    cos_arccos (by linarith [hr.1] : -1 ≤ r) hr.2.le] at h₁
  funext i j
  rw [regular_gram (Set.Ioo_subset_Icc_self hr)]
  by_cases hij : i=j
  · subst j; rw [hm.1.1,ite_eq_left rfl]
  rw [hg i j hij,h₁,ite_eq_right hij]

theorem positive_minimum (hP : Plackett Index) (hr : r ∈ Set.Ioo (-(1:ℝ)/3) 1)
    (hm : Minimizes (arccos r) u) (hp : 0 < chance univ u) : chance univ u = regularVolume r :=
  chance_congr univ (positive_rigidity hP hr hm hp)

end PachSelection.Spherical.Tetra
