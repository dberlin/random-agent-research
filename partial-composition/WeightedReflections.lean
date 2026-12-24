module
public import WeightedWalk
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
@[expose] public section
namespace PartialComposition.Weighted
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {N P X : Type*}

/-- The range of the common projection Λ, independent of the phase input. -/
abbrev walkLambda (V : N → E) : Submodule ℂ E :=
  (Submodule.span ℂ (Set.range V)).topologicalClosureᗮ

theorem mem_walkLambda {V : N → E} {H : E} (h : ∀ n, ⟪V n, H⟫_ℂ = 0) :
    H ∈ walkLambda V := by
  rw [walkLambda, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  have hs : Submodule.span ℂ (Set.range V) ≤ (Submodule.span ℂ {H})ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h n)
  exact fun _ hu => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hs hu)

theorem mem_walkLambda_orthogonal (V : N → E) (n : N) : V n ∈ (walkLambda V)ᗮ :=
  Submodule.le_orthogonal_orthogonal _ (Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_range_self n)))

variable [CompleteSpace E]

/-- Apply the common reflection first, then the reflection for the current phase. -/
def reflectionWalk (V : N → E) (K : Submodule ℂ E) [K.HasOrthogonalProjection] :
    E ≃ₗᵢ[ℂ] E :=
  (walkLambda V).reflection.trans K.reflection

variable {V : N → E} {K : Submodule ℂ E} [K.HasOrthogonalProjection]

theorem reflectionWalk_fixed {H : E} (h : ∀ n, ⟪V n, H⟫_ℂ = 0) (hK : H ∈ K) :
    reflectionWalk V K H = H := by
  change K.reflection ((walkLambda V).reflection H) = H
  rw [Submodule.reflection_mem_subspace_eq_self (mem_walkLambda h),
    Submodule.reflection_mem_subspace_eq_self hK]

theorem reflectionWalk_difference (V : N → E) (n : N) {e : E} (he : e ∈ K)
    (hK : V n - e ∈ Kᗮ) : V n - reflectionWalk V K (V n) = (2 : ℂ) • e := by
  have h := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hK
  rw [map_sub, Submodule.reflection_mem_subspace_eq_self he] at h
  change V n - K.reflection ((walkLambda V).reflection (V n)) = _
  rw [Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    (mem_walkLambda_orthogonal V n), map_neg, sub_neg_eq_add, sub_eq_iff_eq_add.mp h, two_smul]
  abel

/-- A single walk family and cutoff work on all phases, including unpromised ones.
`neg` and `pos` locate the two witness families in the phase space. -/
theorem reflectionWalk_test (V : N → E) (H : P → E) (neg : N → X) (pos : P → X)
    (phase : X → Submodule ℂ E) [∀ x, (phase x).HasOrthogonalProjection]
    {e : E} {W : ℝ} (he : ‖e‖ = 1) (hW : 1 ≤ W)
    (heK : ∀ x, e ∈ phase x) (hV : ∀ n, V n - e ∈ (phase (neg n))ᗮ)
    (hH : ∀ p, H p ∈ phase (pos p)) (horth : ∀ n p, ⟪V n, H p⟫_ℂ = 0)
    (hHe : ∀ p, ⟪H p, e⟫_ℂ = 1) (hHs : ∀ p, ‖H p‖ ^ 2 ≤ 5 / 4)
    (hVs : ∀ n, ‖V n‖ ^ 2 ≤ 1 + 16 * W ^ 2) :
    let q := fun x => walkQ (reflectionWalk V (phase x)) e ⌈20 * W⌉₊
    (∀ x, 0 ≤ q x ∧ q x ≤ 1) ∧ (∀ p, 4 / 5 ≤ q (pos p)) ∧ (∀ n, q (neg n) < 1 / 5) := by
  have test (x : X) := walkQ_test (reflectionWalk V (phase x)) he hW
  exact ⟨fun x => (test x).1,
    fun p => (test (pos p)).2.1 (H p)
      (reflectionWalk_fixed (fun n => horth n p) (hH p)) (hHe p) (hHs p),
    fun n => (test (neg n)).2.2 (V n)
      (reflectionWalk_difference V n (heK _) (hV n)) (hVs n)⟩

#check reflectionWalk
#check reflectionWalk_test
#print axioms reflectionWalk_test
end
end PartialComposition.Weighted
