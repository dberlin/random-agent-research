module

public import BallCentered

@[expose] public section
noncomputable section
namespace PachSelection.BallSection
open ApexSection MeasureTheory Finset Submodule
open scoped RealInnerProductSpace
variable {m : ℕ} {v w : Tuple m}

/-- Match one more vector, keeping all previously matched vectors fixed.
    This works even when the earlier vectors are dependent. -/
lemma align (g : ∀ i j, ⟪v i,v j⟫ = ⟪w i,w j⟫) (s : Finset (Fin (m+1))) :
    ∃ u : V m ≃ₗᵢ[ℝ] V m, ∀ i ∈ s, u (v i) = w i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ _,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨u,h⟩ := ih
    let R := (ℝ ∙ (u (v i)-w i))ᗮ.reflection
    refine ⟨u.trans R,?_⟩
    intro a ha
    change R (u (v a)) = w a
    rcases mem_insert.mp ha with e|ha
    · subst a
      apply reflection_sub
      rw [u.norm_map]
      have e := g i i
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
    have e : u (v a) ∈ (ℝ ∙ (u (v i)-w i))ᗮ := by
      rw [mem_orthogonal_singleton_iff_inner_left,inner_sub_right,u.inner_map_map,h a ha,g,sub_self]
    exact (reflection_mem_subspace_eq_self e).trans (h a ha)

lemma match_vertices (hv : ∑ i, v i = 0) (hw : ∑ i, w i = 0)
    (hd : ∀ i j, dist (v i) (v j)^2 = dist (w i) (w j)^2) :
    ∃ u : V m ≃ₗᵢ[ℝ] V m, ∀ i, u (v i) = w i := by
  let x : Tuple m := fun i => v i - v 0
  let y : Tuple m := fun i => w i - w 0
  have g (i j) : ⟪x i,x j⟫ = ⟪y i,y j⟫ := by
    have h (a b) : ‖x a-x b‖^2 = ‖y a-y b‖^2 := by
      simpa only [x,y,sub_sub_sub_cancel_right,dist_eq_norm] using hd a b
    have e := h i j
    rw [norm_sub_sq_real (x i) (x j),norm_sub_sq_real (y i) (y j)] at e
    have n (a) : ‖x a‖^2 = ‖y a‖^2 := by simpa only [dist_eq_norm] using hd a 0
    linarith only [e,n i,n j]
  obtain ⟨u,h⟩ := align g univ
  have e (i) : u (v i) = w i + (u (v 0) - w 0) := by
    have hi := h i (mem_univ _)
    unfold x y at hi
    rw [map_sub] at hi
    rw [sub_eq_iff_eq_add.mp hi]
    abel
  have t : (∑ i, u (v i)) = ∑ i, (w i + (u (v 0) - w 0)) := sum_congr rfl fun i _ => e i
  rw [← map_sum,hv,map_zero,sum_add_distrib,hw,zero_add,sum_const,card_univ,Fintype.card_fin] at t
  have z : u (v 0) - w 0 = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ] at t
    exact (smul_eq_zero.mp t.symm).resolve_left (by positivity)
  exact ⟨u,fun i => by rw [e,z,add_zero]⟩

end PachSelection.BallSection
