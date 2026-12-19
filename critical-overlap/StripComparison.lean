module
public import KilledKernel

@[expose] public section
namespace CriticalOverlap.Walk
noncomputable section
open Real Finset
open scoped Classical
variable {α : Type} [Fintype α] (p : Walk α)

lemma stripProb_step (n : ℕ) {A h : ℝ} (hh : 0 ≤ h) (hhA : h ≤ A) :
    p.stripProb (n+1) A h = p.mean fun a => p.stripProb n A (h + p.z a) := by
  have cons (a : α) (x : Fin n → α) :
      p.inStrip (n+1) A h (Fin.cons a x) ↔ p.inStrip n A (h + p.z a) x := by
    unfold inStrip
    rw [Fin.forall_fin_succ]
    simp only [Fin.val_zero, Nat.not_lt_zero, filter_false, sum_empty, add_zero,
      show h ∈ Set.Icc 0 A from ⟨hh, hhA⟩, true_and]
    refine forall_congr' fun t => ?_
    rw [sum_filter, Fin.sum_univ_succ, sum_filter]
    simp [add_assoc]
  rw [stripProb, avg_succ]
  simp only [stripProb, cons]

lemma mean_barrier (h b D V : ℝ) :
    p.mean (fun a => (h + p.z a + b) / D * V) = (h + b) / D * V := by
  simp only [mean, ← mul_assoc, ← mul_div_assoc, ← sum_mul, ← sum_div, mul_add,
    sum_add_distrib, p.norm, p.centered, one_mul, add_zero]

/-- Compare the killed payoff with affine barriers up to the first strip exit.
Only paths still in the strip at time `T` incur a unit error. -/
theorem strip_comparison (k T : ℕ) (hk : T ≤ k) (f : ℝ → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {A K L U : ℝ} (ha : 0 < A) (hK : 0 ≤ K)
    (hz : ∀ a, |p.z a| ≤ K) (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hb : ∀ j : ℕ, k-T ≤ j → j ≤ k → ∀ x : ℝ, A ≤ x → x ≤ A+K →
      L ≤ p.run j f x ∧ p.run j f x ≤ U)
    (h : ℝ) (hh : 0 ≤ h) (hhA : h ≤ A) :
    h/(A+K)*L - p.stripProb T A h ≤ p.run k f h ∧
    p.run k f h ≤ (h+K)/A*U + p.stripProb T A h := by
  have hAK : 0 < A + K := add_pos_of_pos_of_nonneg ha hK
  have lower (x : ℝ) (hx : x ≤ A + K) : x/(A+K)*L ≤ L :=
    mul_le_of_le_one_left hL ((div_le_one hAK).mpr hx)
  induction T generalizing k h with
  | zero =>
    have bounds (x : ℝ) : 0 ≤ p.run k f x ∧ p.run k f x ≤ 1 := by
      unfold run
      constructor
      · rw [← p.avg_const k 0]
        apply avg_mono
        intro y
        unfold alive
        split <;> simp [(hf _).1]
      · rw [← p.avg_const k 1]
        apply avg_mono
        intro y
        unfold alive
        split <;> simp [(hf _).2]
    have hA : A ≤ A + K := le_add_of_nonneg_right hK
    have hL1 := (hb k (Nat.sub_le _ _) le_rfl A le_rfl hA).1.trans (bounds A).2
    have hzero : p.stripProb 0 A h = 1 := by simp [stripProb, inStrip, hh, hhA]
    rw [hzero]
    exact ⟨(sub_nonpos.mpr ((lower h (hhA.trans hA)).trans hL1)).trans (bounds h).1,
      (bounds h).2.trans (le_add_of_nonneg_left (by positivity))⟩
  | succ T ih =>
    cases k with
    | zero => omega
    | succ k =>
      have step (a : α) :
          (h + p.z a)/(A+K)*L - p.stripProb T A (h + p.z a) ≤ p.run k f (h + p.z a) ∧
          p.run k f (h + p.z a) ≤ (h + p.z a + K)/A*U + p.stripProb T A (h + p.z a) := by
        have hs : 0 ≤ p.stripProb T A (h + p.z a) := by
          rw [← p.avg_const T 0]
          apply avg_mono
          intro x
          split <;> norm_num
        obtain ⟨hzlo, hzhi⟩ := abs_le.mp (hz a)
        rcases lt_or_ge (h + p.z a) 0 with hneg | hpos
        · rw [run_dead p k f hneg]
          have hx : 0 ≤ h + p.z a + K := by linarith only [hh, hzlo]
          exact ⟨sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
            (div_nonpos_of_nonpos_of_nonneg hneg.le hAK.le) hL).trans hs), by positivity⟩
        rcases le_or_gt (h + p.z a) A with hin | hout
        · exact ih k (by omega) (fun j hj hj' => hb j (by omega) (by omega))
            (h + p.z a) hpos hin
        have hx := add_le_add hhA hzhi
        obtain ⟨hl, hu⟩ := hb k (by omega) (by omega) _ hout.le hx
        have hratio : 1 ≤ (h + p.z a + K)/A :=
          (one_le_div ha).mpr (hout.le.trans (le_add_of_nonneg_right hK))
        exact ⟨(sub_le_self _ hs).trans ((lower _ hx).trans hl),
          hu.trans ((le_mul_of_one_le_left hU hratio).trans (le_add_of_nonneg_right hs))⟩
      have hlo := p.mean_barrier h 0 (A+K) L
      simp only [add_zero] at hlo
      rw [run_step p k f hh, p.stripProb_step T hh hhA, ← hlo, ← p.mean_barrier h K A U]
      unfold mean
      rw [← sum_sub_distrib, ← sum_add_distrib]
      constructor
      · refine sum_le_sum fun a _ => ?_
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (step a).1 (p.nonneg a)
      · refine sum_le_sum fun a _ => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (step a).2 (p.nonneg a)

end
end CriticalOverlap.Walk
