module

public import PachTetraSlope

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Orthant Finset Filter Topology Matrix Real
open scoped MatrixOrder Matrix.Norms.L2Operator

lemma positive_matrix {A : Table} (ha : Positive univ A) : (Matrix.of A).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    change star (A j i) = A i j
    rw [star_trivial,ha.1 j (mem_univ _) i (mem_univ _)]
  intro x hx
  have hn : ∃ i ∈ univ, x i ≠ 0 := by
    by_contra! he
    exact hx (funext fun i => he i (mem_univ _))
  apply (ha.2 x hn).trans_eq
  rw [star_trivial]
  simp only [dotProduct,mulVec,of_apply,mul_sum,mul_assoc]

lemma realize_positive {A : Table} (ha : Positive univ A) : ∃ u : Frame, gram u = A := by
  have h := (positive_matrix ha).posSemidef.nonneg
  let M := CFC.sqrt (Matrix.of A)
  have hm : Mᵀ = M := by
    have he : Mᴴ = M := (CFC.sqrt_nonneg (Matrix.of A)).isSelfAdjoint
    simpa using he
  have he : M*Mᵀ = Matrix.of A := by rw [hm]; exact CFC.sqrt_mul_sqrt_self _ h
  exact ⟨fun i j => M i j,funext fun i => funext fun j => congrArg (fun B : Matrix Index Index ℝ => B i j) he⟩

variable {u : Frame} {B : Table}

lemma line_chance_limit (hu : IsUnitFrame u) {s : ℝ} (hs : 0 < s)
    (hp : ∀ a ∈ Set.Ioc (0:ℝ) s, Positive univ (line (gram u) B a)) :
    Tendsto (fun a => probability univ (line (gram u) B a)) (𝓝[>] 0) (𝓝 (chance univ u)) := by
  obtain ⟨v,hv⟩ := realize_positive (hp s ⟨hs,le_rfl⟩)
  have ht : Tendsto (fun a => a/s) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    have h₀ : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h₀.div_const s
  refine ((chance_mix hu v univ).comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)] with a ha ha'
  apply chance_eq univ (hp a ⟨ha,le_of_lt ha'⟩)
  funext i j
  rw [mix_gram _ _ (show a/s ∈ Set.Icc (0:ℝ) 1 from
    ⟨div_nonneg (le_of_lt ha) hs.le,(div_le_one hs).mpr (le_of_lt ha')⟩),hv,line,line]
  field_simp
  ring

/-- At an essential frame, including a rank-three limit, negative extended
slope on an open segment implies strict descent from the initial event. -/
theorem line_descent (hP : Plackett Index) (hu : IsUnitFrame u) {s : ℝ} (hs : 0 < s)
    (hd : ∀ i, B i i = 0)
    (hp : ∀ a ∈ Set.Ioc (0:ℝ) s, Positive univ (line (gram u) B a) ∧ slope B (line (gram u) B a) < 0) :
    probability univ (line (gram u) B s) < chance univ u := by
  have h₁ : 0 < s/2 := half_pos hs
  have h₂ : s/2 < s := half_lt_self hs
  have h₃ := strict_secant hP (gram u) B hd h₂ (fun a ha => hp a ⟨h₁.trans_le ha.1,ha.2⟩)
  refine h₃.trans_le (ge_of_tendsto (line_chance_limit hu hs (fun a ha => (hp a ha).1)) ?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h₁)] with a ha ha'
  exact (strict_secant hP (gram u) B hd (show a < s/2 from ha') fun b hb =>
    hp b ⟨(show 0 < a from ha).trans_le hb.1,hb.2.trans h₂.le⟩).le

end PachSelection.Spherical.Tetra
