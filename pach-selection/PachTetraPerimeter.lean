module

public import PachFrameMix
public import PachTripleDeficit

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open Orthant Real Finset Filter Topology
variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ]

def edge (u : ι → κ → ℝ) (i j : ι) := arccos (gram u i j)

omit [DecidableEq ι] [Fintype ι] in
lemma edge_continuous (i j : ι) : Continuous (fun u : ι → κ → ℝ => edge u i j) := by
  unfold edge gram dotProduct
  fun_prop

omit [Fintype ι] in
lemma triple_chance_independent (hP : Plackett ι) {u : ι → κ → ℝ}
    (hu : IsUnitFrame u) (hi : LinearIndependent ℝ u) {i j k : ι}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    4*π*(1/2-chance {i,j,k} u) = edge u i j + edge u i k + edge u j k := by
  rw [independent_chance _ hi]
  have h := triple_identity hP hij hki hkj (gram_positive {i,j,k} hi) hu (gram_symmetric u)
  simp only [edge,arccos_eq_pi_div_two_sub_arcsin]
  linarith only [h]

/-- The three-sign formula at a singular frame by adding independent
noise then removing it. The external derivative is only used for positive
definite matrices, not at a singular endpoint. -/
theorem triple_chance (hP : Plackett ι) {u : ι → κ → ℝ} (hu : IsUnitFrame u) {i j k : ι}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    4*π*(1/2-chance {i,j,k} u) = edge u i j + edge u i k + edge u j k := by
  let v (a : ι) : ι → ℝ := Pi.single a 1
  have hv : IsUnitFrame v := by intro a; simp [v,gram,dotProduct,Pi.single_apply]
  have hi : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro z hz a
    simpa [Finset.sum_apply,v,Pi.single_apply,mul_ite] using congrFun hz a
  have hlim (a b : ι) : Tendsto (fun t => edge (mix u v t) a b) (𝓝[>] 0) (𝓝 (edge u a b)) := by
    have hc := ((edge_continuous a b).comp (mix_continuous u v)).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)
    simpa only [ContinuousWithinAt,Function.comp_def,edge,mix_zero] using hc
  have hp := (chance_mix hu v {i,j,k}).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := 4*π)).mul
    ((tendsto_const_nhds (x := (1:ℝ)/2)).sub hp)) ?_
  refine (((hlim i j).add (hlim i k)).add (hlim j k)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with t ht ht'
  exact (triple_chance_independent hP (mix_unit hu hv ⟨le_of_lt ht,le_of_lt ht'⟩)
    (mix_independent u hi ht) hij hki hkj).symm

namespace Tetra
abbrev Index := Fin 4

def perimeter (u : Index → κ → ℝ) (i : Index) :=
  edge u (i.succAbove 0) (i.succAbove 1) + edge u (i.succAbove 0) (i.succAbove 2) +
    edge u (i.succAbove 1) (i.succAbove 2)

lemma perimeter_continuous (i : Index) : Continuous (fun u : Index → κ → ℝ => perimeter u i) :=
  ((edge_continuous _ _).add (edge_continuous _ _)).add (edge_continuous _ _)

lemma erase_triple (i : Index) : univ.erase i = {i.succAbove 0,i.succAbove 1,i.succAbove 2} := by
  fin_cases i <;> decide

theorem deletion_perimeter (hP : Plackett Index) {u : Index → κ → ℝ} (hu : IsUnitFrame u)
    (i : Index) : 4*π*(1/2-deletion u i) = perimeter u i := by
  rw [deletion,erase_triple]
  have h : Function.Injective i.succAbove := Fin.succAbove_right_injective
  exact triple_chance hP hu (h.ne (by decide : (0:Fin 3) ≠ 1))
    (h.ne (by decide : (2:Fin 3) ≠ 0)) (h.ne (by decide : (2:Fin 3) ≠ 1))

end Tetra
end PachSelection.Spherical
