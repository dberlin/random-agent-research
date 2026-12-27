module

public import AllJumpSample

@[expose] public section
noncomputable section
namespace AllJump
open Finset JumpCharge SpectralThinning Move
open scoped BigOperators

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  {P : Cube I → E} {x : Cube I} {ν : Finset I → ℝ} {π : I → ℝ} {q p M D r : ℝ}

omit [Fintype I] in
theorem event_bounds (P : Cube I → E) (x : Cube I) (U : Finset I) :
    0 ≤ event P x U ∧ event P x U ≤ 1 := by unfold event; split <;> norm_num

theorem Law.chance_le (h : Law ν π p) (P : Cube I → E) (x : Cube I) :
    chance ν P x ≤ min (∑ i, π i) 1 := by
  refine le_min (le_trans ?_ h.first) (le_trans ?_ h.total.le)
  · apply sum_le_sum
    intro U _
    apply mul_le_mul_of_nonneg_left _ (h.nonneg U)
    by_cases he : U = ∅
    · have hz : ¬ Hit P x ∅ := by
        rintro ⟨B,hB,_,hpos⟩
        simp [show B = ∅ from by simpa using hB,flip_empty] at hpos
      simp [he,event,hz]
    exact (event_bounds _ _ _).2.trans (by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he))
  · exact sum_le_sum fun U _ => mul_le_of_le_one_right (h.nonneg U) (event_bounds _ _ _).2

/-- `M = min κ 1`, `D = max κ 1`. Using the second moment instead of an
exponential cutoff handles sparse and dense laws with exactly the same argument. -/
theorem Law.retain (h : Law ν π p) (he : M*D = ∑ i, π i) (hM : 0 < M) (hM' : M ≤ 1)
    (hD : 1 ≤ D) (hr : 0 < r) (ha : M*r^4 ≤ chance ν P x) :
    ∃ m : Finset I → ℝ, (∀ U, 0 ≤ m U) ∧ (∀ U, m U ≤ ν U) ∧ M*r^4/2 ≤ ∑ U, m U ∧
      ∀ U, 0 < m U → U.card * r^2 ≤ 2*D ∧ Hit P x U := by
  let m (U : Finset I) := if U.card * r^2 ≤ 2*D then ν U * event P x U else 0
  have hD0 : 0 < D := by linarith
  have hn (U : Finset I) : 0 ≤ m U := by
    unfold m; split; exact mul_nonneg (h.nonneg U) (event_bounds _ _ _).1; exact le_rfl
  have hm (U : Finset I) : m U ≤ ν U := by
    unfold m; split; exact mul_le_of_le_one_right (h.nonneg U) (event_bounds _ _ _).2; exact h.nonneg _
  refine ⟨m,hn,hm,?_,?_⟩
  · have ht := h.second
    rw [← he] at ht
    have h2 : (∑ U, ν U * (U.card : ℝ)^2) ≤ 2*M*D^2 := by
      linarith only [ht, mul_le_mul_of_nonneg_left hD (show 0 ≤ M*D by positivity),
        mul_le_mul_of_nonneg_right hM' (show 0 ≤ M*D^2 by positivity)]
    have point (U : Finset I) : 4*D^2*(ν U * event P x U) ≤
        4*D^2*m U + r^4*(ν U * (U.card : ℝ)^2) := by
      have hu := h.nonneg U
      unfold m; split
      · exact le_add_of_nonneg_right (by positivity)
      · rename_i hs
        have hs' := (sq_le_sq₀ (by positivity) (by positivity)).mpr (not_le.mp hs).le
        linarith only [mul_le_mul_of_nonneg_left hs' hu, mul_le_mul_of_nonneg_left
          (event_bounds P x U).2 (show 0 ≤ 4*D^2*ν U by positivity)]
    have hh := sum_le_sum (s := univ) fun U _ => point U
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hh
    unfold chance at ha
    apply le_of_mul_le_mul_left _ (show 0 < 4*D^2 by positivity)
    linarith only [hh, mul_le_mul_of_nonneg_left h2 (show 0 ≤ r^4 by positivity),
      mul_le_mul_of_nonneg_left ha (show 0 ≤ 4*D^2 by positivity)]
  · intro U hu
    unfold m event at hu
    split_ifs at hu <;> first | exact ⟨by assumption,by assumption⟩ | simp at hu

variable [InnerProductSpace ℝ E]

theorem Law.detect (h : Law ν π p) (he : M*D = ∑ i, π i) (hM : 0 < M) (hM' : M ≤ 1)
    (hD : 1 ≤ D) (hr : 0 < r) (hr' : r ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (hscale : q*M*r^6 = 256*D*p) (ha : M*r^4 ≤ chance ν P x) :
    1 ≤ 2 * splitAvg univ q (fun V => trigger P V x) := by
  obtain ⟨m,hn,hm,ht,hs⟩ := h.retain he hM hM' hD hr ha
  refine h.sample hn hm hq hq' (by positivity)
    ((mul_le_of_le_one_right hM.le (pow_le_one₀ hr.le hr')).trans hM') ht ?_
  intro U hu
  obtain ⟨hs',hit⟩ := hs U hu
  refine ⟨?_,hit⟩
  apply le_of_mul_le_mul_left _ (show 0 < q*r^2 by positivity)
  have hp := h.bound
  have hd : 0 < D := by linarith
  rw [show q*r^2*(U.card * (2/q*p)) = 2*(U.card*r^2)*p by field_simp]
  linarith only [hscale,mul_le_mul_of_nonneg_right hs' hp, mul_nonneg hd.le hp]

end AllJump
#check AllJump.Law.detect
#print axioms AllJump.Law.detect
