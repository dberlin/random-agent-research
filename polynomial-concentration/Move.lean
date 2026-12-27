module

public import MoveDirichlet

@[expose] public section
noncomputable section
namespace Move
open Finset JumpCharge SpectralThinning
open scoped BigOperators

variable {I E F : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : Cube I → E} {W : Cube I → F} {d k : ℕ} {ε p r : ℝ}
  {μ : Cube I → Finset I → ℝ} {ν : Finset I → ℝ}

/-- The mask law is allowed to depend on all exterior signs. Any coupling of
uniform live vectors is allowed; weighting is applied only at the start. -/
theorem Mask.movement (m : Mask μ p) (L : Live I) (hp : Poly univ d P) (hd : 1 ≤ d)
    (hw : Poly univ k W) (h : 0 ≤ p) (hε : 0 < ε) (hε' : ε ≤ 1) :
    maskProb (fun x => ‖W x‖^2) μ (fun x H => L.avg H x (fun y => cost ε (P x) (P y))) ≤
      192*C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)*p)/ε ∧
    maskProb (fun x => ‖W x‖^2) μ (fun x H => L.avg H x (fun y => relativeMove ε (P x) (P y))) ≤
      384*C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)*p)/ε := by
  have hc := (m.pair L).relative_cost le_rfl hp hd hw h hε hε'
  have hm := (m.pair L).relative_move le_rfl hp hd hw h hε hε'
  unfold weightedCost at hc
  simpa only [maskProb, maskMass, size, pair, mixture, L.scale, mul_sum,
    mul_left_comm _ (‖W _‖ ^ 2), mul_one] using And.intro hc hm

/-- Arbitrarily correlated inclusions in a mask independent of the signs. -/
theorem relative_movement (hp : Poly univ d P) (hd : 1 ≤ d) (hw : Poly univ k W)
    (hn : ∀ H, 0 ≤ ν H) (ht : ∑ H, ν H = 1) (hs : ∀ i, (∑ H, if i ∈ H then ν H else 0) ≤ p)
    (h : 0 ≤ p) (hε : 0 < ε) (hε' : ε ≤ 1) :
    maskProb (fun x => ‖W x‖^2) (fun _ => ν) (fun x H => cost ε (P x) (P (flip x H))) ≤
      192*C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)*p)/ε ∧
    maskProb (fun x => ‖W x‖^2) (fun _ => ν) (fun x H => relativeMove ε (P x) (P (flip x H))) ≤
      384*C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)*p)/ε :=
  (independent hn ht hs).movement (reverse I) hp hd hw h hε hε'

theorem resampling (hp : Poly univ d P) (hd : 1 ≤ d) (hw : Poly univ k W) (m : Mask μ p)
    (h : 0 ≤ p) (hε : 0 < ε) (hε' : ε ≤ 1) :
    maskProb (fun x => ‖W x‖^2) μ (fun x H => liveCost P ε H x) ≤
      192*C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)*p)/ε ∧
    maskProb (fun x => ‖W x‖^2) μ (liveMove P ε) ≤
      384*C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)*p)/ε :=
  m.movement (resample I) hp hd hw h hε hε'

def modalC := 300 * (384 * C * 4)

theorem relative_modal (hp : Poly univ d P) (hd : 1 ≤ d) (hw : Poly univ k W) (m : Mask μ p)
    (h : 0 ≤ p) (hr : 0 ≤ r) :
    maskProb (fun x => ‖W x‖^2) μ (modal P r) ≤
      modalC^d * (1+r) * Real.sqrt (((k : ℝ)+1)*p) := by
  have hc := C_pos
  apply modal_of_relative_movement hp hd hr (fun _ => sq_nonneg _) m.nonneg
    (C := 384 * C * 4) (by positivity)
  intro ε hε hε'
  refine (resampling hp hd hw m h hε hε').2.trans ?_
  apply div_le_div_of_nonneg_right _ hε.le
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hC : 1 ≤ 384*C := by linarith [C_one]
  have hc' : 384*C ≤ (384*C)^d := by simpa using pow_le_pow_right₀ hC hd
  have hd' : (d : ℝ) ≤ 2^d := by
    have he := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) d
    norm_num at he
    linarith
  have ht : (d : ℝ)^2 ≤ (4 : ℝ)^d := by
    rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hd' _
  rw [mul_pow]
  exact mul_le_mul hc' ht (by positivity) (by positivity)

theorem iid_modal (hp : Poly univ d P) (hd : 1 ≤ d) (hw : Poly univ k W)
    (h : 0 ≤ p) (h' : p ≤ 1) (hr : 0 ≤ r) :
    iid W p (fun H x => modal P r x H) / size W ≤
      C * (d : ℝ)^2 * (1+r) * Real.sqrt (((k : ℝ)+1)*p) := by
  let v := 1+r^2
  have hv : 1 ≤ v := by unfold v; nlinarith
  have hv' : 0 < v := by linarith
  have hf : Paid P v (fun H x => modal P r x H) := by
    constructor
    · intro H x; unfold modal; split <;> norm_num
    · intro H x hz z; rw [modal_overwrite]; exact modal_of_constant _ _ _ _ _ hz
    · intro H x
      simp only [modal_overwrite, ← expect_mul]
      have he := mul_le_mul_of_nonneg_left (poincare P x H) hv'.le
      have hs : 0 ≤ v * liveSigma P x H^2 := by positivity
      unfold modal
      split
      · rename_i hn
        have ha := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr hn.1.le)).mpr hn.2
        have hm := live_second_moment P x H 0
        simp only [sub_zero] at hm
        unfold v at *
        nlinarith
      · rw [mul_zero]; linarith
  have hc := C_pos
  apply normalize (by positivity)
  refine (hf.transfer hp hd hv hw h h').trans ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ ((k : ℝ)+1)*p), mul_assoc (C * (d : ℝ)^2) (1+r),
    mul_comm (1+r)]
  gcongr
  · exact size_nonneg W
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, by unfold v; nlinarith⟩

end Move
#check Move.relative_tail
#check Move.threshold_tail
#check Move.relative_movement
#check Move.resampling
#check Move.relative_modal
#check Move.iid_fraction
#check Move.iid_modal
#print axioms Move.relative_tail
#print axioms Move.threshold_tail
#print axioms Move.Mask.movement
#print axioms Move.relative_movement
#print axioms Move.resampling
#print axioms Move.relative_modal
#print axioms Move.iid_fraction
#print axioms Move.iid_modal
