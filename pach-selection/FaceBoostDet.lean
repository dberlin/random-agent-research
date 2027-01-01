module

public import FaceLogTransport
public import FaceTrialOrder

@[expose] public section
noncomputable section
namespace PachSelection.GramLift
open Matrix Finset Real
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S L : Matrix ι ι ℝ}

def increment (J : Finset ι) (a : ℝ) (i : ι) := if i ∈ J then a else 0

lemma lower_unit_form (hs : S.PosSemidef) (v : ι → ℝ) :
    1*(v ⬝ᵥ v) ≤ v ⬝ᵥ (1+S) *ᵥ v := by
  rw [one_mul,add_mulVec,one_mulVec,dotProduct_add]
  exact le_add_of_nonneg_right (by simpa only [star_trivial] using hs.dotProduct_mulVec_nonneg v)

lemma diagonal_bonus (hs : S.PosSemidef) (hl : L*(1+S) = 1) (J : Finset ι)
    {a : ℝ} (ha : 0 ≤ a) :
    (a-a^2/2)*J.card - a*(∑ i ∈ J, (1-L i i)) ≤
      log (1+S+diagonal (increment J a)).det-log (1+S).det := by
  let D := diagonal (increment J a)
  let B := 1+S
  have hd : D.PosSemidef := Matrix.PosSemidef.diagonal (fun i => ite_nonneg ha le_rfl)
  have hb := Matrix.PosDef.one.add_posSemidef hs
  have he (v : ι → ℝ) : 1*(v ⬝ᵥ v) ≤ v ⬝ᵥ (B+D) *ᵥ v := by
    unfold B; rw [add_assoc]; exact lower_unit_form (hs.add hd) v
  have ht := log_det_support (hb.add_posSemidef hd).isHermitian hb.isHermitian
    zero_lt_one he (lower_unit_form hs) hl
  change _ ≤ log (B+D).det-log B.det
  refine le_trans ?_ ht
  change _ ≤ ((B+D-B)*Lᵀ).trace - (∑ i, ∑ j, ((B+D) i j-B i j)^2)/(2*1^2)
  have htr : (D*Lᵀ).trace = a*(∑ i ∈ J, L i i) := by
    simp [D,trace,diagonal_mul,increment,ite_mul,← mul_sum]
  have hf : (∑ i, ∑ j, ((B+D) i j-B i j)^2) = J.card*a^2 := by
    have hr (i : ι) : (∑ j, ((B+D) i j-B i j)^2) = if i ∈ J then a^2 else 0 := by
      simp [D,diagonal_apply,increment,ite_pow]
    simp_rw [hr]
    rw [← sum_filter,show univ.filter (fun i => i ∈ J) = J by ext; simp,sum_const,nsmul_eq_mul]
  rw [add_sub_cancel_left,htr,hf,sum_sub_distrib,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma discard_extra (hs : S.PosSemidef) {t : ι → ℝ} (ht : ∀ i, 1 ≤ t i)
    {a : ℝ} (ha : 0 ≤ a) {J : Finset ι} (he : ∀ i ∈ J, 1+a ≤ t i^2) :
    log (1+S+diagonal (increment J a)).det ≤ log (diagonal (fun i => t i^2)+S).det := by
  let D := diagonal (increment J a)
  have hd : D.PosSemidef := Matrix.PosSemidef.diagonal (fun i => ite_nonneg ha le_rfl)
  have hb := (Matrix.PosDef.one.add_posSemidef hs).add_posSemidef hd
  let E := diagonal (fun i => t i^2-(1+increment J a i))
  have hp : E.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i => sub_nonneg.mpr ?_
    unfold increment
    split
    next h => exact he i h
    next => rw [add_zero]; exact one_le_pow₀ (ht i)
  have heq : 1+S+D+E = diagonal (fun i => t i^2)+S := by
    ext i j
    by_cases h : i = j
    · subst j; simp [D,E]; ring
    simp [D,E,h]
  have hh := det_add_psd hb hp
  rw [heq] at hh
  exact Real.log_le_log hb.det_pos hh

end PachSelection.GramLift
