module

public import PachPolarTransfer

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection Real MeasureTheory
open scoped RealInnerProductSpace
variable {m : ℕ} {C : Cone m}
local notation "ι" => Fin (m+1)

/-- Full-dimensional simplicial cones in the ambient Euclidean space. -/
def Simplicial (C : Cone m) := ∃ v : ι → V (m+1),
  LinearIndependent ℝ v ∧ C = PointedCone.hull ℝ (Set.range v)

/-- On the sphere the generating unit vectors have constant mutual
inner product. No assumption is made on its sign. -/
def RegularSimplex (C : Cone m) := ∃ (u : ι → V (m+1)) (a : ℝ),
  LinearIndependent ℝ u ∧ C = PointedCone.hull ℝ (Set.range u) ∧
  (∀ i, ‖u i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪u i,u j⟫ = a

lemma RegularSimplex.simplicial (h : RegularSimplex C) : Simplicial C := by
  obtain ⟨v,_,hv,he,_⟩ := h
  exact ⟨v,hv,he⟩

lemma canonical_regular (m : ℕ) {s : ℝ} (hs : 0 < s) : RegularSimplex (canonical m s hs) := by
  let v := tips (flat m) (scale m s hs)
  have hi : LinearIndependent ℝ v := tips_independent (axis_norm m) _ _
  have he (i j : Fin (m+1)) : ⟪v i,v j⟫ = 1+s*(s*((if i = j then 1 else 0)-1/((m:ℝ)+1))) := by
    rw [show ⟪v i,v j⟫ = _ from tips_gram (axis_norm m) (flat m) (scale m s hs) (scale m s hs) i j,
      shape,shape,scale_apply,scale_apply,real_inner_smul_left,real_inner_smul_right,w_gram]
  have hn : 0 < ‖v 0‖ := norm_pos_iff.mpr (hi.ne_zero 0)
  have hn' (i : Fin (m+1)) : ‖v i‖ = ‖v 0‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,he,he,ite_eq_left rfl,ite_eq_left rfl]
  let u (i : Fin (m+1)) := ‖v 0‖⁻¹ • v i
  let a := 1+s*(s*(0-1/((m:ℝ)+1)))
  refine ⟨u,‖v 0‖⁻¹*(‖v 0‖⁻¹*a),?_,?_,?_,?_⟩
  · exact hi.units_smul (fun _ => Units.mk0 _ (inv_pos.mpr hn).ne')
  · change PointedCone.hull ℝ (Set.range v) = PointedCone.hull ℝ (Set.range u)
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨i,rfl⟩
      have h := (PointedCone.hull ℝ (Set.range u)).smul_mem hn.le
        (PointedCone.subset_hull (Set.mem_range_self i))
      change ‖v 0‖ • (‖v 0‖⁻¹ • v i) ∈ _ at h
      rwa [smul_inv_smul₀ hn.ne'] at h
    · rintro _ ⟨i,rfl⟩
      exact PointedCone.smul_mem _ (inv_pos.mpr hn).le (PointedCone.subset_hull (Set.mem_range_self i))
  · intro i
    rw [show u i = ‖v 0‖⁻¹ • v i from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
      hn' i,inv_mul_cancel₀ hn.ne']
  · intro i j hij
    unfold u
    rw [real_inner_smul_left,real_inner_smul_right,he,ite_eq_right hij]

theorem simplicial_comparison (hm : 0 < m) (ft : 2 ≤ m → FejesToth m) (hC : Simplicial C) :
    ∃ (s : ℝ) (hs : 0 < s), angle (dual C) = angle (dual (canonical m s hs)) ∧
      angle C ≤ angle (canonical m s hs) ∧
      (angle C = angle (canonical m s hs) ↔ Congruent C (canonical m s hs)) := by
  obtain ⟨v,hv,rfl⟩ := hC
  obtain ⟨z,hz,e,L,hp,hd⟩ := polar_coordinates v hv
  obtain ⟨h₁,h₂⟩ := paired_charts hz hp hd
  exact fixed_dual_transfer hm ft h₁ h₂

/-- Theorem 8 (`k=m+1`). For each feasible prescribed dual solid angle,
a regular spherical simplex attains the maximum of the primal solid
angle. Its complete equality class consists of its orthogonal images.
The only external hypothesis is weak simplex–ball comparison in the
transverse dimension, and that input is unnecessary for intervals. -/
theorem theorem8 (hm : 0 < m) (ft : 2 ≤ m → FejesToth m) (p : ℝ)
    (feasible : ∃ C : Cone m, Simplicial C ∧ angle (dual C) = p) :
    ∃ R : Cone m, RegularSimplex R ∧ angle (dual R) = p ∧
      ∀ C : Cone m, Simplicial C → angle (dual C) = p →
        angle C ≤ angle R ∧ (angle C = angle R ↔ Congruent C R) := by
  obtain ⟨C,hC,hp⟩ := feasible
  obtain ⟨r,hr,he,_⟩ := simplicial_comparison hm ft hC
  refine ⟨canonical m r hr,canonical_regular m hr,he.symm.trans hp,?_⟩
  intro D hD hD'
  obtain ⟨s,hs,hs',h₁,h₂⟩ := simplicial_comparison hm ft hD
  have hrs := canonical_unique hm hr hs ((he.symm.trans hp).trans (hD'.symm.trans hs'))
  subst s
  exact ⟨h₁,h₂⟩

end PachSelection.PolarComparison
