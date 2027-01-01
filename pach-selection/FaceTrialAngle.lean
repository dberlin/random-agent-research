module

public import FaceCenteredChart
public import FaceLogRegular
public import BallConsequences

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open Matrix GramLift ApexSection Real Finset MeasureTheory BallSection
open scoped RealInnerProductSpace
variable {m : ℕ}
local notation "ι" => Fin (m+1)

lemma trial_section_bound {v : ι → V (m+1)} {t : ι → ℝ} {z : V (m+1)} {e : Frame z} {L : Change m}
    (ht : ∀ i, 0 < t i) (hz : ‖z‖ = 1) (hb : ∀ i, (Fintype.card ι:ℝ)*t i*⟪z,v i⟫ = 1)
    (he : ∀ i, tips e L i = ((Fintype.card ι:ℝ)*t i) • v i) (hp : (normalGram v).PosDef)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    (Fintype.card ι:ℝ)^Fintype.card ι * trial (normalGram v) u ≤ (sectionGram L).det := by
  let q := (Fintype.card ι:ℝ)
  let w := ∑ i, u i • v i
  have hd := centered_dominates v t z ht hz hb u hu
  have hw : 0 < ‖w‖ := by
    by_contra! h
    have h₀ : ‖w‖ = 0 := h.antisymm (norm_nonneg _)
    change _ ≤ ‖w‖^Fintype.card ι * _ at hd
    rw [h₀,zero_pow Fintype.card_pos.ne',zero_mul] at hd
    exact hd.not_gt (prod_pos fun i _ => hu i)
  have hq : 0 < q := by unfold q; positivity
  have eq : trial (normalGram v) u = (normalGram v).det * q^Fintype.card ι *
      ((∏ i, u i)/‖w‖^Fintype.card ι)^2 := by
    rw [trial,gram_energy,prod_pow,div_pow]
    change (normalGram v).det * (∏ i, u i)^2 / ((‖w‖^2)^Fintype.card ι/q^Fintype.card ι) = _
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    field_simp
  rw [eq,centered_determinant hz he]
  have h : ((∏ i, u i)/‖w‖^Fintype.card ι)^2 ≤ (∏ i, t i)^2 := by
    apply pow_le_pow_left₀ (div_nonneg (prod_nonneg fun i _ => (hu i).le) (by positivity))
    rw [div_le_iff₀ (by positivity),mul_comm]; exact hd
  have h₁ := mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg (q^Fintype.card ι)) hp.det_pos.le)
  unfold q at h₁ ⊢
  linarith only [h₁]

lemma scale_gram {s r : ℝ} (hr : 0 < r) (h : r = 1+s-(Fintype.card ι:ℝ)*s)
    {b : ℝ} (hb : 0 < b) (hb' : b^2 = (Fintype.card ι:ℝ)*(1+s)/r) :
    sectionGram (scale m b hb) = ((Fintype.card ι:ℝ)/r) • referenceGram ι s := by
  have hq : 0 < (m:ℝ)+1 := by positivity
  rw [Fintype.card_fin,Nat.cast_succ] at h hb' ⊢
  ext i j
  simp only [sectionGram,Matrix.of_apply,shape,scale_apply,real_inner_smul_left,real_inner_smul_right,
    w_gram,Matrix.smul_apply,smul_eq_mul,referenceGram,← mul_assoc,← sq]
  rw [hb']
  split_ifs <;> field_simp <;> linarith only [h]

lemma regular_trial_det {s r : ℝ} (hr : 0 < r) (h : r = 1+s-(Fintype.card ι:ℝ)*s)
    {b : ℝ} (hb : 0 < b) (hb' : b^2 = (Fintype.card ι:ℝ)*(1+s)/r) :
    (sectionGram (scale m b hb)).det = (Fintype.card ι:ℝ)^Fintype.card ι * trial (referenceGram ι s) 1 := by
  have hq : (0:ℝ) < Fintype.card ι := by positivity
  rw [scale_gram hr h hb hb',Matrix.det_smul,trial,reference_energy,← h,mul_div_cancel_left₀ _ hq.ne']
  simp only [Pi.one_apply,one_pow,prod_const_one,mul_one,div_pow]
  ring

lemma smaller_dual (hm : 0 < m) {s : ℝ} (hs : 0 < s)
    {C : Cone m} {z : V (m+1)} {e : Frame z} {L : Change m}
    (hd : Chart (dual C) e (opposite L))
    (h : (sectionGram (scale m s hs)).det < (sectionGram L).det) :
    angle (dual C) < angle (dual (canonical m s hs)) := by
  have hv := section_volume_strict h
  obtain ⟨b,hb,hv'⟩ := same_volume_scale (opposite L) hm
  rw [opposite_scale,hv',scale_volume,scale_volume] at hv
  have hlt : b < ((m:ℝ)+1)/s := by
    by_contra! hge
    exact hv.not_ge (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hge m)
      (model_positive m).le)
  rw [canonical_dual,canonical_angle]
  exact (equal_volume_profile hm (fun _ => fejes_toth hm) hd hb hv').trans_lt
    (profile_strict hm hb.le (show 0 ≤ ((m:ℝ)+1)/s by positivity) hlt)

/-- A strict normalized trial is enough: no optimization condition on the
submitted vector is needed. -/
theorem trial_strict_angle (hm : 0 < m) (v : ι → V (m+1)) (hv : LinearIndependent ℝ v)
    (hp : (normalGram v).PosDef) {s r : ℝ} (hr : 0 < r) (h : r = 1+s-(Fintype.card ι:ℝ)*s)
    {b : ℝ} (hb : 0 < b) (hb' : b^2 = (Fintype.card ι:ℝ)*(1+s)/r)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (ht : trial (referenceGram ι s) 1 < trial (normalGram v) u) :
    angle (dual (PointedCone.hull ℝ (Set.range v))) < angle (dual (canonical m b hb)) := by
  obtain ⟨t,z,e,L,ht',hz,hbal,he,hd⟩ := centered_chart v hv
  apply smaller_dual hm hb hd
  rw [regular_trial_det hr h hb hb']
  exact (mul_lt_mul_of_pos_left ht (by positivity)).trans_le (trial_section_bound ht' hz hbal he hp hu)

end PachSelection.PolarComparison
