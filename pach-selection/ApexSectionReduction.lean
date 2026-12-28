module

public import ApexSectionInterval
public import ApexSectionArea

@[expose] public section
noncomputable section
namespace PachSelection.ApexSection
open MeasureTheory Real Finset ApexSlope.Bary ApexProfile ApexGap ConeRow
open scoped RealInnerProductSpace Classical

variable {m : ℕ}

private theorem zero_face (v : Fin (0+1) → V 0) : simplex v = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact ⟨unit 0,unit_mem _,Subsingleton.elim _ x⟩

private theorem zero_compare (P Q : Pyramid 0) (hH : P.H < 2) (eq : P.H = Q.H) :
    volume.real P.clipped ≤ volume.real Q.clipped := by
  obtain ⟨hi,he⟩ := slice_formula P.e P.hz P.clipped_compact
  obtain ⟨hi',he'⟩ := slice_formula Q.e Q.hz Q.clipped_compact
  rw [he,he']
  apply integral_mono hi hi'
  intro s
  dsimp only
  let t := (s - (1-P.H))/P.H
  have a : s = P.height t := by rw [Pyramid.height,show P.H*t = s-(1-P.H) from mul_div_cancel₀ _ P.hH.ne',add_sub_cancel]
  have b : P.height t = Q.height t := by rw [Pyramid.height,Pyramid.height,eq]
  by_cases ht : t ∈ Set.Icc (0:ℝ) 1
  · have r : Q.radius t = P.radius t := by rw [Pyramid.radius,Pyramid.radius,eq]
    rw [a,P.slice_clipped hH ht,b,Q.slice_clipped (eq ▸ hH) ht,r,zero_face,zero_face]
  · have em : slice P.e P.clipped (P.height t) = ∅ :=
      Set.eq_empty_of_subset_empty ((P.clip_subset t).trans_eq (P.slice_outside ht))
    rw [a,em,measureReal_empty]
    exact measureReal_nonneg

theorem replacement (h : 2 ≤ m → FejesToth m) : Replacement m := by
  intro p z M X Y hp hz hY he _ hd
  let P : Pyramid m := {
    p := p, z := z, M := M, H := exp Y, hz := hz, hH := exp_pos _,
    hp := by rw [real_inner_comm,hY]; ring, he := he }
  let Q := reference m X Y
  have hH : P.H < 2 := by
    have b := abs_real_inner_le_norm p z
    rw [hz,mul_one] at b
    have l := (abs_lt.mp (b.trans_lt hp)).1
    change exp Y < 2
    linarith
  rcases m.eq_zero_or_pos with rfl|hm
  · exact zero_compare P Q hH rfl
  have cmp : FejesToth m := by
    rcases eq_or_lt_of_le (show 1 ≤ m from hm) with ho|hl
    · subst m; exact interval_comparison
    · exact h hl
  have dq : |Q.M.det| = referenceJac m * exp X := by
    change |(edgeMatrix m X Y).det| = _
    rw [edge_det hm,abs_of_pos (mul_pos (referenceJac_pos m) (exp_pos X))]
  apply P.compare Q hm hH rfl
  intro t ht
  apply cmp _ _ _ (P.rad_pos hH ht) (regular m X Y ht.1)
  · rw [P.face_area hm ht.1,show |P.M.det| = referenceJac m * exp X from hd]
    exact mul_pos (pow_pos ht.1 _) (div_pos (mul_pos (referenceJac_pos m) (exp_pos _))
      (mul_pos P.hH (Nat.cast_pos.mpr (Nat.factorial_pos _))))
  · rw [P.face_area hm ht.1,Q.face_area hm ht.1,dq,
      show |P.M.det| = referenceJac m * exp X from hd]
    rfl

/-- Only the two external Euclidean inequalities remain, and the comparison
of one-dimensional sections is proved, not assumed. -/
theorem apex (hm : 0 < m) (pl : PrekopaLeindler (m+1)) (ft : 2 ≤ m → FejesToth m)
    (x : ApexSlope.Vertices (m+1)) (p : V (m+1)) (hx : (ballAugment x).det ≠ 0) :
    (∏ i, ballConeVolume x i p) ^ (↑(m+1+1 : ℕ) : ℝ)⁻¹ ≤ ballKappa (m+1) * regularSolidAngle (m+1) ∧
      ((∏ i, ballConeVolume x i p) ^ (↑(m+1+1 : ℕ) : ℝ)⁻¹ = ballKappa (m+1) * regularSolidAngle (m+1) ↔
        p = 0 ∧ ApexRegular x) :=
  ApexProfile.apex hm (ApexGap.concavity hm pl) (replacement ft) x p hx

#check replacement
#check apex
#print axioms replacement
#print axioms apex

end PachSelection.ApexSection
