module
public import StripComparison

@[expose] public section
namespace CriticalOverlap.Walk
noncomputable section
open Real Finset
open scoped Classical
variable {α : Type} [Fintype α] (p : Walk α)

/-- The probability of exiting above the strip by time `T` is a common factor
for every payoff. Paths still in the strip contribute only to the upper error. -/
theorem exit_factor (k T : ℕ) (hk : T ≤ k) {A K : ℝ} (ha : 0 < A) (hK : 0 ≤ K)
    (hz : ∀ a, |p.z a| ≤ K) (h : ℝ) (hh : 0 ≤ h) (hhA : h ≤ A) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ (h+K)/A ∧ ∀ (f : ℝ → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ L U : ℝ, (∀ j : ℕ, k-T ≤ j → j ≤ k → ∀ x : ℝ, A ≤ x → x ≤ A+K →
        L ≤ p.run j f x ∧ p.run j f x ≤ U) →
      w * L ≤ p.run k f h ∧ p.run k f h ≤ w * U + p.stripProb T A h := by
  induction T generalizing k h with
  | zero =>
    refine ⟨0, le_rfl, by positivity, fun f hf L U _ => ?_⟩
    have hzero : p.stripProb 0 A h = 1 := by simp [stripProb, inStrip, hh, hhA]
    rw [zero_mul, zero_mul, zero_add, hzero, run]
    constructor
    · rw [← p.avg_const k 0]
      apply avg_mono
      intro x
      unfold alive
      split <;> simp [(hf _).1]
    · rw [← p.avg_const k 1]
      apply avg_mono
      intro x
      unfold alive
      split <;> simp [(hf _).2]
  | succ T ih =>
    cases k with
    | zero => omega
    | succ k =>
      have step (a : α) :
          ∃ w : ℝ, 0 ≤ w ∧ w ≤ (h + p.z a + K)/A ∧
            ∀ (f : ℝ → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            ∀ L U : ℝ, (∀ j : ℕ, k-T ≤ j → j ≤ k → ∀ x : ℝ, A ≤ x → x ≤ A+K →
              L ≤ p.run j f x ∧ p.run j f x ≤ U) →
            w * L ≤ p.run k f (h + p.z a) ∧
            p.run k f (h + p.z a) ≤ w * U + p.stripProb T A (h + p.z a) := by
        have hs : 0 ≤ p.stripProb T A (h + p.z a) := by
          rw [← p.avg_const T 0]
          apply avg_mono
          intro x
          split <;> norm_num
        obtain ⟨hzlo, hzhi⟩ := abs_le.mp (hz a)
        rcases lt_or_ge (h + p.z a) 0 with hneg | hpos
        · have hx : 0 ≤ h + p.z a + K := by linarith only [hh, hzlo]
          refine ⟨0, le_rfl, div_nonneg hx ha.le, fun f _ L U _ => ?_⟩
          simp only [run_dead p k f hneg, zero_mul, zero_add, le_refl, true_and, hs]
        rcases le_or_gt (h + p.z a) A with hin | hout
        · exact ih k (Nat.le_of_succ_le_succ hk) _ hpos hin
        refine ⟨1, zero_le_one, (one_le_div ha).mpr
          (hout.le.trans (le_add_of_nonneg_right hK)), fun f _ L U hb => ?_⟩
        obtain ⟨hl, hu⟩ := hb k (Nat.sub_le _ _) le_rfl _ hout.le (add_le_add hhA hzhi)
        rw [one_mul, one_mul]
        exact ⟨hl, hu.trans (le_add_of_nonneg_right hs)⟩
      choose w hw0 hwA hw using step
      refine ⟨p.mean w, sum_nonneg (fun a _ => mul_nonneg (p.nonneg a) (hw0 a)), ?_, ?_⟩
      · have hbar := p.mean_barrier h K A 1
        simp only [mul_one] at hbar
        rw [← hbar]
        exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hwA a) (p.nonneg a)
      intro f hf L U hb
      have bounds (a : α) := hw a f hf L U (fun j hj hj' => hb j (by omega) (by omega))
      rw [run_step p k f hh, p.stripProb_step T hh hhA]
      unfold mean
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      constructor
      · refine sum_le_sum fun a _ => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (bounds a).1 (p.nonneg a)
      · refine sum_le_sum fun a _ => ?_
        rw [mul_assoc, ← mul_add]
        exact mul_le_mul_of_nonneg_left (bounds a).2 (p.nonneg a)

end
end CriticalOverlap.Walk
