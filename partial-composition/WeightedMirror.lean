module
public import WeightedPort
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section
namespace PartialComposition.Weighted.Delay
open scoped InnerProductSpace
noncomputable section

abbrev Active (I : Type) := Option (I × Bool) → ℝ

def pack {I : Type} (s : ℝ) (a b : I → ℝ) : Active I
  | none => s
  | some (i, false) => a i
  | some (i, true) => b i

variable {I : Type} [Fintype I]

def dot (u v : Active I) := u none * v none + ∑ i,
  (u (some (i,false)) * v (some (i,false)) + u (some (i,true)) * v (some (i,true)))

private theorem dot_inner (u v : Active I) :
    dot u v = ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_option, Fintype.sum_prod_type]
  simp [dot, mul_comm, add_comm]

theorem mirror {X Y : Type} (V : X → Active I) (H : Y → Active I)
    (orth : ∀ x y, dot (V x) (H y) = 0) :
    ∃ A : Active I →ₗ[ℝ] Active I, (∀ u v, dot (A u) (A v) = dot u v) ∧
      (∀ x, A (V x) = -V x) ∧ ∀ y, A (H y) = H y := by
  let e := (WithLp.linearEquiv 2 ℝ (Active I)).symm
  let K := Submodule.span ℝ (Set.range (fun y => e (H y)))
  refine ⟨(e.trans (K.reflection.toLinearEquiv.trans e.symm)).toLinearMap, ?_, ?_, ?_⟩
  · intro u v
    rw [dot_inner, dot_inner]
    change ⟪e (e.symm (K.reflection (e u))), e (e.symm (K.reflection (e v)))⟫_ℝ = ⟪e u, e v⟫_ℝ
    rw [e.apply_symm_apply, e.apply_symm_apply, LinearIsometryEquiv.inner_map_map]
  · intro x
    have hs : K ≤ (Submodule.span ℝ {e (V x)})ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y, rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      rw [real_inner_comm]
      exact (dot_inner _ _).symm.trans (orth x y)
    have hx : e (V x) ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      exact fun _ hu => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hs hu)
    change e.symm (K.reflection (e (V x))) = _
    rw [Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hx, map_neg,
      e.symm_apply_apply]
  · intro y
    have hy : e (H y) ∈ K := Submodule.subset_span (Set.mem_range_self y)
    change e.symm (K.reflection (e (H y))) = _
    rw [Submodule.reflection_mem_subspace_eq_self hy, e.symm_apply_apply]

theorem mirror_budget {J Ω : Type} {w : J → ℕ} {coords : J → Ω → ℝ} {d : ℕ}
    (A : Active I →ₗ[ℝ] Active I) {u : Ω → Active I}
    (hu : ∀ i, Budget w coords d (fun z => u z i)) (k : Option (I × Bool)) :
    Budget w coords d (fun z => A (u z) k) := by
  classical
  have expand (z : Ω) : A (u z) k = ∑ i, A (Pi.single i 1) k * u z i := by
    have h : ∑ i, u z i • (Pi.single i 1 : Active I) = u z := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    exact (congrArg (fun v => A v k) h).symm.trans (by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm])
  simp_rw [expand]
  exact Budget.sum _ (fun i z => A (Pi.single i 1) k * u z i) fun i _ => (hu i).smul _

#check mirror
#print axioms mirror
#check mirror_budget
#print axioms mirror_budget
end
end PartialComposition.Weighted.Delay
