module

public import PachGramExtension

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open Finset Real Filter Topology
variable {ι κ ν : Type} [Fintype κ] [Fintype ν]

def IsUnitFrame (u : ι → κ → ℝ) := ∀ i, gram u i i = 1

lemma IsUnitFrame.nonzero {u : ι → κ → ℝ} (hu : IsUnitFrame u) (i : ι) : u i ≠ 0 := by
  intro he
  have h := hu i
  rw [gram,he,zero_dotProduct] at h
  exact zero_ne_one h

/-- Interpolate correlations rather than individual normals. This stays
on the unit spheres and remains meaningful for singular endpoints. -/
def mix (u : ι → κ → ℝ) (v : ι → ν → ℝ) (t : ℝ) (i : ι) : κ ⊕ ν → ℝ :=
  Sum.elim (fun j => √(1-t)*u i j) (fun j => √t*v i j)

omit [Fintype κ] [Fintype ν] in
lemma mix_continuous (u : ι → κ → ℝ) (v : ι → ν → ℝ) : Continuous (mix u v) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  cases j <;> simp only [mix,Sum.elim_inl,Sum.elim_inr] <;> fun_prop

lemma mix_gram (u : ι → κ → ℝ) (v : ι → ν → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (i j : ι) : gram (mix u v t) i j = (1-t)*gram u i j+t*gram v i j := by
  unfold gram dotProduct
  rw [Fintype.sum_sum_type,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    simp only [mix,Sum.elim_inl]
    linear_combination u i k * u j k * sq_sqrt (sub_nonneg.mpr ht.2)
  · refine sum_congr rfl fun k _ => ?_
    simp only [mix,Sum.elim_inr]
    linear_combination v i k * v j k * sq_sqrt ht.1

lemma mix_zero (u : ι → κ → ℝ) (v : ι → ν → ℝ) : gram (mix u v 0) = gram u := by
  funext i j
  simp [mix_gram u v (show (0:ℝ) ∈ Set.Icc 0 1 by simp)]

lemma mix_unit {u : ι → κ → ℝ} {v : ι → ν → ℝ} (hu : IsUnitFrame u) (hv : IsUnitFrame v)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : IsUnitFrame (mix u v t) := by
  intro i
  rw [mix_gram _ _ ht,hu,hv]
  ring

variable [Fintype ι]

lemma chance_mix {u : ι → κ → ℝ} (hu : IsUnitFrame u) (v : ι → ν → ℝ) (I : Finset ι) :
    Tendsto (fun t => chance I (mix u v t)) (𝓝 0) (𝓝 (chance I u)) := by
  have hn (i : ι) : mix u v 0 i ≠ 0 := by
    apply IsUnitFrame.nonzero
    intro j
    rw [mix_zero,hu]
  rw [← chance_congr I (mix_zero u v)]
  exact (chance_continuous I hn).comp (mix_continuous u v).continuousAt

omit [Fintype κ] [Fintype ν] in
lemma mix_independent (u : ι → κ → ℝ) {v : ι → ν → ℝ} (hv : LinearIndependent ℝ v)
    {t : ℝ} (ht : 0 < t) : LinearIndependent ℝ (mix u v t) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro a ha
  apply hv a
  funext j
  have h := congrFun ha (Sum.inr j)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mix,Sum.elim_inr,Pi.zero_apply] at h
  apply mul_left_cancel₀ (sqrt_pos.mpr ht).ne'
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,Pi.zero_apply,mul_zero]
  simpa only [mul_left_comm (√t)] using h

end PachSelection.Spherical
