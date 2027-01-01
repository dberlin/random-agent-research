module

public import PachRefineCovariance
public import PachLightBasic
import all PachShiftBody

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open MeasureTheory Finset Metric WithLp Module
variable {ι : Type*} [Fintype ι] {a c : ℝ}

lemma slice_convex : Convex ℝ (slice ι a c) := shiftSlice_convex

lemma slice_interior (ha : 0 < a) (hac : a < c) : (0 : EuclideanSpace ℝ ι) ∈ interior (slice ι a c) :=
  shiftSlice_interior ha hac

lemma slice_coord (ha : 0 ≤ a) (hac : a ≤ c) {z : EuclideanSpace ℝ ι} (hz : z ∈ slice ι a c)
    (j : ι) : |z j| ≤ c ∧ z j ≤ a := by
  obtain ⟨lo,hi⟩ := hz.1 j
  exact ⟨abs_le.mpr ⟨by linarith only [lo,ha],hi.trans hac⟩,hi⟩

lemma slice_radius (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1) :
    slice ι a c ⊆ closedBall 0 ((Fintype.card ι:ℝ)+1) := by
  intro z hz
  rw [mem_closedBall_zero_iff]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _j : ι, (1:ℝ)^2 := sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _)
      ((Real.norm_eq_abs _).le.trans ((slice_coord ha hac hz j).1.trans hc)) _
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,one_pow,mul_one]
      nlinarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]

variable {d k : ℕ}

def domain (i : Fin d) (a c : ℝ) : Set (ShiftSpace i) := slice {j // j ≠ i} a c

lemma domain_box (i : Fin d) (ha : 0 ≤ a) (hac : a ≤ c) {z : ShiftSpace i}
    (hz : z ∈ domain i a c) : lightBox i c a (lightPad i z) :=
  lightBox_pad (ha.trans hac) ha ⟨slice_coord ha hac hz,neg_le.mp hz.2.2⟩

lemma others_card (i : Fin (k+1)) : Fintype.card {j // j ≠ i} = k := by
  change Fintype.card {j : Fin (k+1) // ¬ j = i} = k
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin]
  omega

lemma domain_rank (i : Fin (k+1)) : finrank ℝ (ShiftSpace i) = k := by
  rw [finrank_euclideanSpace,others_card]

lemma domain_volume (i : Fin (k+1)) {b L : ℝ} (hb : 0 < b) (hL : L ≤ (k:ℝ)+1)
    (tail : ((k:ℝ)+1)*(1-L/((k:ℝ)+1))^k ≤ 1/2) :
    b^k/(2*k.factorial:ℝ) ≤ volume.real (domain i (b/((k:ℝ)+1)) (b*L/((k:ℝ)+1))) := by
  let d := (k:ℝ)+1
  have pos : 0 < d := by unfold d; positivity
  have hda : ((k:ℝ)+1)*(b/d) = b := mul_div_cancel₀ _ pos.ne'
  have hcb : b*L/d ≤ b := (div_le_iff₀ pos).mpr (mul_le_mul_of_nonneg_left hL hb.le)
  have hv := simplex_caps_volume (Fintype.equivFinOfCardEq (others_card i)) hda hb.le hcb
  rw [show b-b*L/d = b*(1-L/d) by ring,mul_pow] at hv
  have hc := mul_le_mul_of_nonneg_right tail (show 0 ≤ b^k/(k.factorial:ℝ) by positivity)
  change d*(1-L/d)^k*_ ≤ _ at hc
  rw [show b^k/(2*k.factorial:ℝ) = 1/2*(b^k/(k.factorial:ℝ)) by ring]
  change b^k/(k.factorial:ℝ) ≤ volume.real (domain i (b/d) (b*L/d)) + d*_ at hv
  change _ ≤ volume.real (domain i (b/d) (b*L/d))
  simp only [div_eq_mul_inv] at hv hc ⊢
  linarith only [hv,hc]

end PachSelection.Refine
