module

public import BallOverlap

@[expose] public section
noncomputable section
namespace PachSelection.BallSection
open ApexSection MeasureTheory Finset
variable {m : ℕ}

lemma average_cost (x y : V m) :
    2*‖average x y‖^2 + ‖x-y‖^2/2 = ‖x‖^2 + ‖y‖^2 := by
  rw [average,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_add_sq_real,norm_sub_sq_real]
  ring

lemma energy_gap (v : Tuple m) (i j : Fin (m+1)) :
    2*energy (mirror v i j) + (∑ a, ‖v a-opposite v i j a‖^2/2) = 2*energy v := by
  have h : ∑ a, ‖opposite v i j a‖^2 = energy v := by
    simp only [opposite,LinearIsometryEquiv.norm_map]
    exact Equiv.sum_comp (Equiv.swap i j) (fun a => ‖v a‖^2)
  calc
    _ = ∑ a, (2*‖mirror v i j a‖^2 + ‖v a-opposite v i j a‖^2/2) := by
      rw [energy,sum_add_distrib,mul_sum]
    _ = ∑ a, (‖v a‖^2 + ‖opposite v i j a‖^2) :=
      sum_congr rfl fun a _ => average_cost (v a) (opposite v i j a)
    _ = 2*energy v := by rw [sum_add_distrib,h,two_mul,energy]

/-- Realizing all transpositions, including trivial ones, is convenient
    for obtaining permutation-independent distances. -/
def Symmetric (v : Tuple m) : Prop := ∀ i j a, v a = opposite v i j a

lemma fixed (v : Tuple m) (i j : Fin (m+1)) (h : energy v ≤ energy (mirror v i j))
    (a : Fin (m+1)) : v a = opposite v i j a := by
  by_contra ne
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have lo := single_le_sum (s:=univ) (f:=fun b => ‖v b-opposite v i j b‖^2/2)
    (fun b _ => by positivity) (mem_univ a)
  have s : 0 < ‖v a-opposite v i j a‖^2/2 := by positivity
  linarith only [h,energy_gap v i j,lo,s]

lemma symmetric_replacement (v : Tuple m) (hv : 0 < volume.real (simplex v)) (r : ℝ) :
    ∃ w : Tuple m, volume.real (simplex w) = volume.real (simplex v) ∧ captured r v ≤ captured r w ∧
      Symmetric w := by
  obtain ⟨w,he,ho,hmin⟩ := minimizer v r
  refine ⟨w,he,ho,fun i j a => ?_⟩
  by_cases e : i = j
  · subst j
    simp [opposite,line]
    exact (Submodule.reflection_mem_subspace_eq_self Submodule.mem_top).symm
  have ne := (injective (hv.trans_eq he.symm)).ne e
  exact fixed w i j (hmin _ (mirror_area w i j ne) (mirror_overlap w i j ne r)) a

end PachSelection.BallSection
