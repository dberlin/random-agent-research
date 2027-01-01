module

public import PromisePopulationVolume

@[expose] public section
noncomputable section
namespace PartialComposition.Population
open Finset Module
open scoped Classical
variable {Ω : Type} [Fintype Ω]

/-- Bounded projection onto a given space of functions. No compatibility
between projections for different degrees is assumed. -/
structure Projection (V : Submodule ℝ (Ω → ℝ)) where
  op : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)
  output : ∀ p, op p ∈ V
  fix : ∀ p ∈ V, op p = p
  bound : ∀ p, ‖op p‖ ≤ (finrank ℝ V : ℝ) * ‖p‖

theorem projection_exists (V : Submodule ℝ (Ω → ℝ)) : Nonempty (Projection V) := by
  obtain ⟨B,unit,small⟩ := volume_basis V
  let N := Fin (finrank ℝ V)
  have ex (i : N) : ∃ L : (Ω → ℝ) →L[ℝ] ℝ, (∀ x : V, L x.val = B.coord i x) ∧ ‖L‖ ≤ 1 := by
    have h (x : V) : ‖B.coord i x‖ ≤ 1*‖x‖ := by rw [one_mul]; exact small i x
    let f := (B.coord i).mkContinuous 1 h
    obtain ⟨g,eq,e⟩ := exists_extension_norm_eq V f
    exact ⟨g,eq,e.le.trans (f.opNorm_le_bound zero_le_one h)⟩
  choose L onV le using ex
  let P : (Ω → ℝ) →ₗ[ℝ] V := {
    toFun := fun p => ∑ i, L i p • B i
    map_add' := by intros; simp only [map_add,add_smul,sum_add_distrib]
    map_smul' := by intros; simp only [map_smul,smul_sum,smul_smul,smul_eq_mul,RingHom.id_apply] }
  refine ⟨⟨V.subtype.comp P,fun p => (P p).property,?_,?_⟩⟩
  · intro p hp
    have h : P p = ⟨p,hp⟩ := by
      change (∑ i, L i p • B i) = (⟨p,hp⟩ : V)
      refine Eq.trans (sum_congr rfl ?_) (B.sum_repr ⟨p,hp⟩)
      intro i _
      exact congrArg (fun a : ℝ => a • B i) (onV i ⟨p,hp⟩)
    exact congrArg Subtype.val h
  intro p
  change ‖∑ i, L i p • B i‖ ≤ _
  calc
    _ ≤ ∑ i, ‖L i p • B i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : N, ‖p‖ := by
      apply sum_le_sum
      intro i _
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (unit i)).trans
        (((L i).le_of_opNorm_le (le i) p).trans (one_mul _).le)
    _ = _ := by simp [N,nsmul_eq_mul]

def projection (V : Submodule ℝ (Ω → ℝ)) : Projection V := Classical.choice (projection_exists V)

/-- Even for incoherent choices of projections, the *difference* cancels
all lower degrees; its norm is additive, not multiplicative. -/
lemma difference {V W : Submodule ℝ (Ω → ℝ)} (v : V ≤ W) (A : Projection V) (B : Projection W)
    (p q : Ω → ℝ) (small : p-q ∈ V) : B.op p - A.op p = B.op q - A.op q := by
  have e := (B.fix _ (v small)).trans (A.fix _ small).symm
  rw [map_sub,map_sub] at e
  funext z
  have point := congrFun e z
  simp only [Pi.sub_apply] at point ⊢
  linarith only [point]

lemma difference_bound {V W : Submodule ℝ (Ω → ℝ)} (A : Projection V) (B : Projection W)
    (p : Ω → ℝ) : ‖B.op p - A.op p‖ ≤ ((finrank ℝ W:ℝ) + finrank ℝ V) * ‖p‖ := by
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (B.bound p) (A.bound p))

end PartialComposition.Population
