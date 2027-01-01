module

public import FaceClippedChoice

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights.Clipped
open GramLift.Rounding Finset
variable {n q : ℕ} {F : FacetWeights n} {C : Clipped F q}
local notation "ι" => Fin (n+2)

lemma shift_feasible {z v : ι → ℝ} (hqn : q ≤ n) (hz : C.feasible z)
    (hs : ∀ i, v i ≠ 0 → i ∈ C.light ∧ z i = 1 ∧ C.a i ≤ 1/2)
    (hv : (∑ i, v i) = 0) (hb : ∀ i, |v i| ≤ 2) {t : ℝ} (ht : |t| ≤ 1/8) :
    C.feasible ((fun i => (z i+C.a i)/2)+t • v) := by
  let y := fun i => (z i+C.a i)/2
  have he := C.midpoint hqn hz
  constructor
  · intro i
    change y i.val+t*v i.val ∈ Set.Icc (0:ℝ) 1
    by_cases hi : v i.val = 0
    · rw [hi,mul_zero,add_zero]; exact he.1 i
    obtain ⟨_,h₁,h₂⟩ := hs _ hi
    have h₃ := mul_le_mul ht (hb i.val) (abs_nonneg _) (by norm_num)
    rw [← abs_mul,abs_le] at h₃
    unfold y
    constructor <;> linarith only [h₁,h₂,h₃.1,h₃.2,C.a_pos i.val]
  have h₀ : (∑ i ∈ C.light, v i) = 0 := by
    rw [← hv]
    exact sum_subset (subset_univ _) fun i _ hi => by_contra fun h => hi (hs i h).1
  rw [C.total_on]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,h₀,mul_zero,add_zero]
  exact (C.total_on y).symm.trans he.2

lemma perturb_form {z v : ι → ℝ} (hs : ∀ i, v i ≠ 0 → i ∈ C.light) :
    let y := fun i => (z i+C.a i)/2
    C.score (y+(1/8:ℝ) • v)+C.score (y+(-(1/8):ℝ) • v) =
      2*C.score y+2*(1/8:ℝ)^2*form F v v := by
  let y := fun i => (z i+C.a i)/2
  let X := blockOf F.signedEntry C.light
  have hh (i j) : X i j = X j i := F.signed_symm i.val j.val
  have he : liftTo C.light (restrictTo C.light v) = v := by
    funext i
    by_cases hi : i ∈ C.light
    · rw [lift_in _ _ _ hi]; rfl
    rw [lift_out _ _ _ hi]
    exact (show v i = 0 from by_contra fun h => hi (hs i h)).symm
  obtain ⟨L,c,h⟩ := C.score_form
  have h₀ : form F v v = bilinear X (restrictTo C.light v) (restrictTo C.light v) := by
    rw [show X = blockOf F.signedEntry C.light from rfl,← lift_form,he]
    rfl
  change C.score (y+(1/8:ℝ) • v)+C.score (y+(-(1/8):ℝ) • v) =
    2*C.score y+2*(1/8:ℝ)^2*form F v v
  rw [h₀,h,h,h]
  exact second_difference hh L c (restrictTo C.light y) (restrictTo C.light v) (1/8)

theorem perturb_bound {b : ℝ} (hq : 2 ≤ q) (hqn : q ≤ n) (hb : 0 ≤ b)
    (hX : ∀ I : Finset ι, I.card ≤ q → (∀ i ∈ I, ∀ j ∈ I, 0 ≤ F.signedEntry i j) →
      GramLift.Rounding.mass F.signedEntry I ≤ b*I.card) {z v : ι → ℝ} (hz : C.binary z)
    (hm : ∀ y, C.binary y → C.score y ≤ C.score z)
    (hs : ∀ i, v i ≠ 0 → i ∈ C.light ∧ z i = 1 ∧ C.a i ≤ 1/2)
    (hv : (∑ i, v i) = 0) (hw : ∀ i, |v i| ≤ 2) :
    form F v v ≤ 48*C.variation z+768*b := by
  have hu := C.score_round hq hb hX hm (shift_feasible hqn hz.1 hs hv hw
    (show |(1/8:ℝ)| ≤ 1/8 by norm_num))
  have hl := C.score_round hq hb hX hm (shift_feasible hqn hz.1 hs hv hw
    (show |(-(1/8):ℝ)| ≤ 1/8 by norm_num))
  have hh := perturb_form (C := C) (z := z) (fun i hi => (hs i hi).1)
  have he := C.half_score z
  dsimp only at hh
  unfold score at hu hl hh he
  linarith only [hu,hl,hh,he]

end PachSelection.FacetWeights.Clipped
