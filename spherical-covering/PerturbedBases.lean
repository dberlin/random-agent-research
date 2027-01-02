module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! A common generic right-hand side for all bases of a finite site family.
Only degeneracies at full rank need to be removed. The weights perturb the
supporting equations, never the sites or the cones they generate. -/

namespace SphericalCovering.Triangulation

open Module MeasureTheory Filter Topology
open scoped RealInnerProductSpace

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {v : ι → E} {w : ι → ℝ}

/-- Candidate bases are indexed by site tuples. The same unordered basis
may be represented by several tuples at this stage. -/
def Candidate (v : ι → E) (n : ℕ) :=
  {f : Fin n → ι // ∃ b : Basis (Fin n) ℝ E, ∀ i, b i = v (f i)}

instance [Finite ι] : Finite (Candidate v n) := by unfold Candidate; infer_instance

def Candidate.basis (c : Candidate v n) : Basis (Fin n) ℝ E := Classical.choose c.2

theorem Candidate.site (c : Candidate v n) (i : Fin n) : c.basis i = v (c.1 i) :=
  Classical.choose_spec c.2 i

/-- The interpolating linear form is determined by its values on the basis. -/
def Candidate.form (c : Candidate v n) (w : ι → ℝ) : E →ₗ[ℝ] ℝ :=
  c.basis.constr ℝ (fun i => w (c.1 i))

theorem Candidate.tight (c : Candidate v n) (w : ι → ℝ) (i : Fin n) :
    c.form w (c.basis i) = w (c.1 i) := c.basis.constr_basis ℝ _ i

def Candidate.feasible (c : Candidate v n) (w : ι → ℝ) : Prop :=
  ∀ j, c.form w (v j) ≤ w j

/-- Each slack is a linear form on weight space. -/
def Candidate.slack (c : Candidate v n) (j : ι) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun w := w j - c.form w (v j)
  map_add' w u := by
    have he : c.form (w + u) = c.form w + c.form u := by
      apply c.basis.ext
      intro i
      rw [LinearMap.add_apply, c.tight, c.tight, c.tight, Pi.add_apply]
    rw [he, LinearMap.add_apply, Pi.add_apply]
    abel
  map_smul' t w := by
    have he : c.form (t • w) = t • c.form w := by
      apply c.basis.ext
      intro i
      rw [LinearMap.smul_apply, c.tight, c.tight, Pi.smul_apply]
    simp only [he, LinearMap.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_sub]

theorem Candidate.slack_apply (c : Candidate v n) (j : ι) (w : ι → ℝ) :
    c.slack j w = w j - c.form w (v j) := rfl

/-- The j-th weight can be changed independently of all basis weights if
that index does not occur. This works even in the presence of repeated sites. -/
theorem Candidate.proper_kernel (c : Candidate v n) {j : ι} (hj : j ∉ Set.range c.1) :
    (c.slack j).ker ≠ ⊤ := by
  classical
  let u : ι → ℝ := fun k => if k = j then 1 else 0
  have he : c.form u = 0 := by
    apply c.basis.ext
    intro i
    rw [c.tight, LinearMap.zero_apply]
    exact ite_eq_right (fun hij => hj ⟨i, hij⟩)
  intro h
  have hu : u ∈ (c.slack j).ker := by rw [h]; trivial
  rw [LinearMap.mem_ker, c.slack_apply, he, LinearMap.zero_apply, sub_zero] at hu
  exact one_ne_zero ((ite_eq_left (rfl : j = j) : u j = 1).symm.trans hu)

/-- Positive perturbed heights, nondegeneracy of full-rank active sets, and
preservation of support at the original sites. -/
structure Good (v : ι → E) (n : ℕ) (w : ι → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  generic : ∀ (c : Candidate v n) j, c.form w (v j) = w j → j ∈ Set.range c.1
  stable : ∀ c : Candidate v n, c.feasible w → c.feasible 1

variable [Fintype ι]

private theorem generic_ae (v : ι → E) (n : ℕ) :
    ∀ᵐ w : ι → ℝ ∂volume, ∀ (c : Candidate v n) j,
      c.form w (v j) = w j → j ∈ Set.range c.1 := by
  refine ae_all_iff.mpr fun c => ae_all_iff.mpr fun j => ?_
  by_cases hj : j ∈ Set.range c.1
  · exact Filter.Eventually.of_forall fun _ _ => hj
  rw [ae_iff]
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume _ (c.proper_kernel hj))
  intro w hw
  rw [SetLike.mem_coe, LinearMap.mem_ker, c.slack_apply]
  exact sub_eq_zero.mpr (by_contra fun h => hw fun he => False.elim (h he.symm))

/-- Infeasibility is open for a fixed candidate: a violated inequality
remains violated for all nearby weights. Intersect these finitely many
neighborhoods before choosing any maximizing basis. -/
private theorem stable_near (v : ι → E) (n : ℕ) :
    ∀ᶠ w : ι → ℝ in 𝓝 1, ∀ c : Candidate v n, c.feasible w → c.feasible 1 := by
  refine eventually_all.mpr fun c => ?_
  by_cases h : c.feasible 1
  · exact Filter.Eventually.of_forall fun _ _ => h
  unfold Candidate.feasible at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  have hneg : c.slack j 1 < 0 := sub_neg.mpr hj
  have ht := (c.slack j).continuous_of_finiteDimensional.continuousAt.eventually_lt
    continuousAt_const hneg
  filter_upwards [ht] with w hw
  exact fun hf => False.elim (hw.not_ge (sub_nonneg.mpr (hf j)))

theorem exists_good (v : ι → E) (n : ℕ) : ∃ w, Good v n w := by
  have hp : ∀ᶠ w : ι → ℝ in 𝓝 1, ∀ i, 0 < w i :=
    eventually_all.mpr fun i => continuousAt_const.eventually_lt
      (continuous_apply i).continuousAt (show 0 < (1 : ι → ℝ) i from zero_lt_one)
  have h := hp.and (stable_near v n)
  have hm := Measure.measure_pos_of_mem_nhds (volume : Measure (ι → ℝ)) h
  by_contra hbad
  have ha := generic_ae v n
  rw [ae_iff] at ha
  apply hm.ne'
  refine measure_mono_null ?_ ha
  intro w hw hg
  exact hbad ⟨w, hw.1, hg, hw.2⟩

variable [FiniteDimensional ℝ E]

omit [Fintype ι] in
theorem represent_form (L : E →ₗ[ℝ] ℝ) : ∃ z : E, ∀ x : E, ⟪z, x⟫ = L x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨z, hz⟩ := (InnerProductSpace.toDual ℝ E).surjective (LinearMap.toContinuousLinearMap L)
  refine ⟨z, fun x => ?_⟩
  rw [← InnerProductSpace.toDual_apply_apply, hz]
  rfl

omit [Fintype ι] in
theorem Good.support (hw : Good v n w) (c : Candidate v n) (hc : c.feasible w) :
    ∃ z : E, (∀ j, ⟪z, v j⟫ ≤ 1) ∧ ∀ i, ⟪z, c.basis i⟫ = 1 := by
  obtain ⟨z, hz⟩ := represent_form (c.form 1)
  refine ⟨z, fun j => ?_, fun i => ?_⟩
  · rw [hz]; exact hw.stable c hc j
  · rw [hz, c.tight]; rfl

end
end SphericalCovering.Triangulation
