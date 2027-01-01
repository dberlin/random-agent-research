module

public import PachRefineCut

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix Real Module WithLp
open scoped InnerProductSpace
variable {d : ℕ}

abbrev Map (d : ℕ) := Space d →ₗ[ℝ] Space d

def quad (T : Mat d) (u : Space d) := u.ofLp ⬝ᵥ T *ᵥ u.ofLp

structure Dual (T : Mat d) (P : Map d) : Prop where
  pos : ∀ u : Space d, ‖u‖ = 1 → 0 < quad T u
  bound : ∀ u v : Space d, ⟪u,v⟫_ℝ^2 ≤ quad T u * ‖P v‖^2
  large : ∀ v, ‖v‖ ≤ ‖P v‖

lemma witness {L V : Plane d} {X : Space d} (cut : L ≤ Vᗮ) (hit : 0 < ‖L.starProjection X‖^2) :
    ∃ u ∈ L, ‖u‖ = 1 ∧ ∀ w ∈ V, ⟪u,X-w⟫_ℝ = ‖L.starProjection X‖ := by
  let Y := L.starProjection X
  have yn : ‖Y‖ ≠ 0 := fun e => hit.ne' (by change ‖Y‖^2 = 0; rw [e,zero_pow (by decide)])
  have mem : Y ∈ L := L.starProjection_apply_mem _
  have orth : X-Y ∈ Lᗮ := by
    unfold Y
    rw [← Submodule.starProjection_orthogonal_val]
    exact Lᗮ.starProjection_apply_mem _
  have dot : ⟪Y,X-Y⟫_ℝ = 0 := (Submodule.mem_orthogonal L _).mp orth _ mem
  rw [inner_sub_right,real_inner_self_eq_norm_sq,sub_eq_zero] at dot
  refine ⟨‖Y‖⁻¹ • Y,L.smul_mem _ mem,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ yn]
  intro w hw
  have vanish : ⟪Y,w⟫_ℝ = 0 := (Submodule.mem_orthogonal' V _).mp (cut mem) _ hw
  rw [real_inner_smul_left,inner_sub_right,vanish,sub_zero,dot,sq,← mul_assoc,inv_mul_cancel₀ yn,one_mul]

lemma pull (P : Map d) (Y : Fin d → Space d) (S : Finset (Fin d)) (X : Space d) :
    ∃ w ∈ sp Y S, (sp (P ∘ Y) S)ᗮ.starProjection (P X) = P (X-w) := by
  have le : sp (P ∘ Y) S ≤ (sp Y S).map P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨Y j,Submodule.subset_span (Set.mem_range_self j),rfl⟩
  obtain ⟨w,hw,eq⟩ := le ((sp (P ∘ Y) S).starProjection_apply_mem (P X))
  exact ⟨w,hw,by rw [Submodule.starProjection_orthogonal_val,map_sub,eq]⟩

lemma schur {T : Mat d} {P : Map d} (metric : Dual T P) (Y : Fin d → Space d)
    (S : Finset (Fin d)) (X u : Space d) {r : ℝ} (unit : ‖u‖ = 1)
    (proj : ∀ w ∈ sp Y S, r ≤ ⟪u,X-w⟫_ℝ^2) :
    r / quad T u ≤ ‖(sp (P ∘ Y) S)ᗮ.starProjection (P X)‖^2 := by
  obtain ⟨w,hw,eq⟩ := pull P Y S X
  rw [eq,div_le_iff₀ (metric.pos _ unit),mul_comm]
  exact (proj w hw).trans (metric.bound u (X-w))

end PachSelection.Refine
