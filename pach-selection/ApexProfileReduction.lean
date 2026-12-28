module

public import ApexProfileGeometry

@[expose] public section
noncomputable section
namespace PachSelection.ApexProfile
open MeasureTheory Real Set Matrix Finset ApexSlope ApexSlope.Bary ConeRow
open scoped RealInnerProductSpace

variable {m k : ℕ}

/-- A general tangent pyramid in physical space, in its edge coordinates. -/
abbrev Edge (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

def edgeMap (M : Edge k) (u : Chart k) : Point k := WithLp.toLp 2 (M.toLin' u)

def actual (p : Point k) (M : Edge k) := (fun u => p + edgeMap M u) '' body k 1

def clipVolume (p : Point k) (M : Edge k) :=
  volume.real (Metric.closedBall 0 1 ∩ actual p M)

theorem reference_clipVolume (m : ℕ) (X Y : ℝ) :
    clipVolume (center m Y) (edgeMatrix m X Y) = overlap m X Y := rfl

/-- The original tangent generators are precisely the old edge columns
scaled by `k tᵢⱼ`. Diagonal entries of the contact array never enter. -/
def factor (t : Contacts k) (i : Fin (k+1)) (j : Fin k) := (k:ℝ)*t i (i.succAbove j)

def generators (x : Vertices k) (t : Contacts k) (i : Fin (k+1)) : Edge k :=
  edges x i * diagonal (factor t i)

theorem generators_apply (x : Vertices k) (t : Contacts k) (i : Fin (k+1)) (u : Chart k) :
    edgeMap (generators x t i) u = liftEdges x i (fun j => factor t i j * u j) := by
  ext j
  change ((edges x i * diagonal (factor t i)).toLin' u) j =
    ((edges x i).toLin' (fun l => factor t i l * u l)) j
  have e : (diagonal (factor t i)) *ᵥ u = fun l => factor t i l * u l :=
    funext fun l => by rw [mulVec_diagonal]
  rw [toLin'_apply,← mulVec_mulVec,e,toLin'_apply]

theorem generators_plane (x : Vertices k) (t : Contacts k) (i : Fin (k+1)) (p z : Point k)
    (he : ∀ j, i ≠ j → (k:ℝ)*t i j*⟪z,x j - x i⟫ = 1-⟪p,z⟫) (u : Chart k) :
    ⟪z,edgeMap (generators x t i) u⟫ = (1-⟪p,z⟫) * ∑ j, u j := by
  rw [generators_apply,liftEdges_apply,inner_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [real_inner_smul_right,← he _ (Fin.succAbove_ne _ _).symm,factor]
  ring

private theorem factor_pos (hk : 0 < k) {t : Contacts k} {i : Fin (k+1)}
    (ht : ∀ j, i ≠ j → 0 < t i j) (j : Fin k) : 0 < factor t i j :=
  mul_pos (by positivity) (ht _ (Fin.succAbove_ne _ _).symm)

theorem generators_det (x : Vertices (m+1)) (t : Contacts (m+1)) (i : Fin (m+1+1))
    (ht : ∀ j, i ≠ j → 0 < t i j) :
    |(generators x t i).det| = referenceJac m * apexPyramidRatio x t i := by
  have hp := factor_pos (Nat.succ_pos m) ht
  have h : ∏ j, factor t i j = (↑(m+1 : ℕ) : ℝ)^(m+1) * ∏ j ∈ Finset.univ.erase i, t i j := by
    have p : ∏ j, t i (i.succAbove j) = ∏ j ∈ Finset.univ.erase i, t i j := by
      have l := Fin.prod_univ_succAbove (i.insertNth 1 (fun j => t i (i.succAbove j))) i
      rw [← mul_prod_erase Finset.univ _ (Finset.mem_univ i)] at l
      simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,one_mul] at l
      rw [← l]
      apply prod_congr rfl
      intro j hj
      obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq (mem_erase.mp hj).1
      simp
    simp only [factor,Finset.prod_mul_distrib,Finset.prod_const,card_univ,Fintype.card_fin,p]
  rw [generators,det_mul,det_diagonal,abs_mul,edges_det,abs_of_pos (prod_pos fun j _ => hp j),h]
  have e : ((↑(m+1 : ℕ) : ℝ) / (↑(m+1 : ℕ) + (1:ℝ))) ^ ((↑(m+1 : ℕ) : ℝ) / 2) =
      scale m ^ (m+1) := by
    have hsc : scale m = √((↑(m+1 : ℕ) : ℝ)/(↑(m+1 : ℕ)+(1:ℝ))) := by
      rw [scale,Nat.cast_succ,show (m:ℝ)+1+1 = m+2 by ring]
    rw [hsc,sqrt_eq_rpow,← rpow_mul_natCast (by positivity : 0 ≤ ((↑(m+1 : ℕ) : ℝ)/(↑(m+1 : ℕ)+(1:ℝ))))]
    congr 1
    ring
  rw [apexPyramidRatio,e,referenceJac,show (↑(m+1 : ℕ) : ℝ)+1 = (m:ℝ)+2 by push_cast; ring]
  have sc : 0 < scale m := by unfold scale; positivity
  field_simp

theorem contact_cut (hk : 0 < k) (x : Vertices k) (t : Contacts k) (i : Fin (k+1))
    (p z : Point k) (hp : ‖p‖ < 1) (hz : ‖z‖ = 1) (ht : ∀ j, i ≠ j → 0 < t i j)
    (he : ∀ j, i ≠ j → (k:ℝ)*t i j*⟪z,x j - x i⟫ = 1-⟪p,z⟫) :
    Metric.closedBall 0 1 ∩ ballCone x i p =
      Metric.closedBall 0 1 ∩ actual p (generators x t i) := by
  have hf := factor_pos hk ht
  have h0 : 0 < 1-⟪p,z⟫ := by
    have h := real_inner_le_norm p z
    rw [hz,mul_one] at h
    linarith
  ext y
  simp only [Set.mem_inter_iff,Metric.mem_closedBall,dist_zero_right,ballCone,Set.mem_ofPred_eq,
    actual,Set.mem_image]
  apply and_congr_right
  intro hy
  constructor
  · rintro ⟨v,hv,rfl⟩
    let u := fun j => v (i.succAbove j) / factor t i j
    have eq : edgeMap (generators x t i) u = ∑ j, v j • (x j - x i) := by
      rw [generators_apply,liftEdges_row]
      simp only [u,mul_div_cancel₀ _ (hf _).ne']
    refine ⟨u,⟨fun j => div_nonneg (hv _) (hf j).le,?_⟩,by rw [eq]⟩
    rw [← eq] at hy
    have h := real_inner_le_norm z (p+edgeMap (generators x t i) u)
    rw [hz,one_mul,inner_add_right,real_inner_comm p z,generators_plane x t i p z he] at h
    apply (mul_le_mul_iff_right₀ h0).mp
    linarith
  · rintro ⟨u,hu,rfl⟩
    let v : Fin (k+1) → ℝ := i.insertNth 0 (fun j => factor t i j * u j)
    refine ⟨v,?_,?_⟩
    · intro j
      by_cases e : j = i
      · subst j; simp [v]
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq e
      simpa [v] using mul_nonneg (hf l).le (hu.1 l)
    · rw [generators_apply,liftEdges_row]
      simp [v]

/-- Physical comparisons only. The clipped pyramid need not be regular and
its apex need not lie on the axis. The centroid condition is included. -/
def Replacement (m : ℕ) : Prop :=
  ∀ (p z : Point (m+1)) (M : Edge (m+1)) (X Y : ℝ), ‖p‖ < 1 → ‖z‖ = 1 →
    exp Y = 1-⟪p,z⟫ → (∀ u, ⟪z,edgeMap M u⟫ = exp Y * ∑ j, u j) →
    p + edgeMap M (fun _ => 1/((m:ℝ)+1)) = z → |M.det| = referenceJac m * exp X →
    clipVolume p M ≤ overlap m X Y

/-- Actual log-concavity, restricted to segments issuing from the regular
comparison pyramid. The reference value is a constant, hence cancels. -/
def Concavity (m : ℕ) : Prop :=
  ∀ X Y : ℝ, exp Y < 2 → 0 < overlap m X Y →
    ConcaveOn ℝ (Set.Icc 0 1) (fun t : ℝ => log (overlap m (t*X) (t*Y)))

theorem replacement_comparison (hm : 0 < m) (hs : Replacement m) :
    SectionComparison (m+1) (law m) := by
  intro x p hx hp t z i ht hz hu he
  let R := apexPyramidRatio x t i
  let H := 1-⟪p,z i⟫
  have hH := abs_real_inner_le_norm p (z i)
  rw [hu,mul_one] at hH
  obtain ⟨hl,hh⟩ := abs_lt.mp (hH.trans_lt hp)
  have h : 0 < H := sub_pos.mpr hh
  have hR : 0 < R := by
    have det := abs_pos.mpr hx
    have pos : 0 < ∏ j ∈ Finset.univ.erase i, t i j := prod_pos fun j hj => ht j (mem_erase.mp hj).1.symm
    unfold R apexPyramidRatio
    positivity
  have hc : p + edgeMap (generators x t i) (fun _ => 1/((m:ℝ)+1)) = z i := by
    rw [hz,generators_apply,liftEdges_row]
    have h' (j) : factor t i j * (1/((m:ℝ)+1)) = t i (i.succAbove j) := by
      rw [factor,Nat.cast_succ]
      field_simp
    simp_rw [h']
  have cmp := hs p (z i) (generators x t i) (log R) (log H) hp hu (exp_log h)
    (fun u => by rw [exp_log h,generators_plane x t i p (z i) he]) hc
    (by rw [exp_log hR,generators_det x t i ht])
  rw [overlap_profile hm _ _ (by rw [exp_log h]; unfold H; linarith)] at cmp
  rw [ballConeVolume,contact_cut (Nat.succ_pos m) x t i p (z i) hp hu ht he]
  exact cmp

private theorem profile_pos (m : ℕ) (X Y : ℝ) (hy : exp Y < 2) : 0 < profile (m+1) (law m) X Y := by
  have hb (b : Radius) : 0 < ray (m+1) X Y b := pow_pos (root_spec (exp_pos _) hy (exp_pos _) b).1 _
  have ha : Measurable (ray (m+1) X Y) := by unfold ray root den rad; fun_prop
  have hi : Integrable (ray (m+1) X Y) (law m) := by
    apply (integrable_const (1:ℝ)).mono' ha.aestronglyMeasurable
    apply ae_of_all
    intro b
    rw [Real.norm_eq_abs,abs_of_pos (hb b)]
    have l := root_spec (exp_pos _) hy (show 0 < exp (2*(X-Y)/(↑(m+1 : ℕ)-(1:ℝ))) from exp_pos _) b
    exact pow_le_one₀ l.1.le l.2.1
  have h : 0 < ∫ b, ray (m+1) X Y b ∂law m := by
    rw [integral_pos_iff_support_of_nonneg (fun b => (hb b).le) hi]
    have e : Function.support (ray (m+1) X Y) = Set.univ := Set.eq_univ_of_forall fun b => (hb b).ne'
    rw [e,measure_univ]
    exact one_pos
  exact div_pos (mul_pos (exp_pos _) h) (mass_pos _ _)

theorem concavity_profile (hm : 0 < m) (hc : Concavity m) : RayConcavity (m+1) (law m) := by
  intro X Y hy hp
  let C := ballKappa (m+1) * regularSolidAngle (m+1)
  have hC : 0 < C := mul_pos (ballKappa_pos (Nat.succ_pos m)) (regularSolidAngle_pos (Nat.succ_pos m))
  have h := hc X Y hy (by rw [overlap_profile hm X Y hy]; exact mul_pos hC hp)
  have e (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : log (overlap m (t*X) (t*Y)) =
      log C + log (profile (m+1) (law m) (t*X) (t*Y)) := by
    have le : exp (t*Y) < 2 := by
      rcases le_total Y 0 with l|l
      · have := exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 l)
        rw [exp_zero] at this
        linarith
      · exact (exp_le_exp.mpr (mul_le_of_le_one_left l ht.2)).trans_lt hy
    rw [overlap_profile hm _ _ le,log_mul hC.ne' (profile_pos m _ _ le).ne']
  refine ⟨h.1,?_⟩
  intro x hx y hy' a b ha hb hab
  have s := h.2 hx hy' ha hb hab
  dsimp only at s
  rw [e x hx,e y hy',e _ (h.1 hx hy' ha hb hab)] at s
  simp only [smul_eq_mul] at s ⊢
  linarith only [s,congrArg (· * log C) hab]

theorem apex (hm : 0 < m) (hc : Concavity m) (hs : Replacement m)
    (x : Vertices (m+1)) (p : Point (m+1)) (hx : (ballAugment x).det ≠ 0) :
    (∏ i, ballConeVolume x i p) ^ (↑(m+1+1 : ℕ) : ℝ)⁻¹ ≤ ballKappa (m+1) * regularSolidAngle (m+1) ∧
      ((∏ i, ballConeVolume x i p) ^ (↑(m+1+1 : ℕ) : ℝ)⁻¹ = ballKappa (m+1) * regularSolidAngle (m+1) ↔
        p = 0 ∧ ApexRegular x) :=
  apex_of_regular_law hm (concavity_profile hm hc) (replacement_comparison hm hs) x p hx

#check generators_det
#check contact_cut
#check replacement_comparison
#check concavity_profile
#check apex
#print axioms generators_det
#print axioms contact_cut
#print axioms replacement_comparison
#print axioms concavity_profile
#print axioms apex

end PachSelection.ApexProfile
