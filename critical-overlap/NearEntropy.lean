module
public import OrderedEntropy
public import RecordRate

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset Real
open scoped Classical

private lemma interval_card {k : ℕ} (S : Finset (Fin k)) (lo width : ℕ)
    (h : ∀ i ∈ S, lo ≤ i.val ∧ i.val < lo + width) : S.card ≤ width := by
  refine le_trans (card_le_card_of_injOn (t := range width) (fun i => i.val - lo) ?_ ?_)
    (card_range width).le
  · intro i hi
    have := h i hi
    exact mem_range.mpr (by dsimp only; omega)
  · intro i hi j hj he
    have hi' := h i hi
    have hj' := h j hj
    exact Fin.ext (by dsimp only at he; omega)

namespace CriticalSource
variable (s : CriticalSource) (ha : 1/2 ≤ s.a) {n : ℕ}
include ha

private lemma step_abs_le (z : Bool × Bool) : |s.walk.z z| ≤ |log (1-s.a)| := by
  have hp := sub_pos.mpr s.ha'
  have hw : 1-s.a ≤ s.bit z.1 ∧ s.bit z.1 ≤ 1 := by
    cases z.1 <;> simp only [bit, Bool.false_eq_true, ↓reduceIte] <;> constructor <;>
      linarith [s.ha']
  have hl := log_le_log hp hw.1
  have hu := log_nonpos (s.bit_pos z.1).le hw.2
  have h₂ : log 2 ≤ |log (1-s.a)| := by
    have h := log_le_log hp (show 1-s.a ≤ (2:ℝ)⁻¹ by linarith)
    rw [log_inv] at h
    linarith only [h, neg_le_abs (log (1-s.a))]
  change |-log (s.bit z.1) - (if z.2 then log 2 else 0)| ≤ _
  have h₀ : 0 ≤ log 2 := log_nonneg (by norm_num)
  split <;> rw [abs_le] <;> constructor <;> linarith only [hl, hu, h₂, h₀, neg_le_abs (log (1-s.a))]

private lemma score_move (m : Mask n) (y : Bits n) (t u : Time n) (D : ℕ)
    (htu : t ≤ u) (hd : u.val ≤ t.val + D) :
    |score (s.law n) m y t - score (s.law n) m y u| ≤ D * |log (1-s.a)| := by
  let A (v : Time n) := (univ : Finset (Fin n)).filter fun i => i.val < v.val
  have hs : A t ⊆ A u := fun i hi => mem_filter.mpr
    ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hi).2 htu⟩
  have hc : (A u \ A t).card ≤ D := by
    apply interval_card _ t.val
    intro i hi
    simp only [A, mem_sdiff, mem_filter, mem_univ, true_and] at hi
    omega
  have he : ∑ i ∈ A u \ A t, s.walk.z (letters n m y i) =
      score (s.law n) m y t - score (s.law n) m y u := by
    rw [sum_sdiff_eq_sub hs]
    unfold A
    rw [prefix_steps, prefix_steps, neg_sub_neg]
  rw [← he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _
    (fun i _ => s.step_abs_le ha (letters n m y i))).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (abs_nonneg _)

/-- Moving the start of a suffix test by at most `D` coordinates costs at most
`D` bounded increments, including the extra prefix if the new start is earlier. -/
theorem belowProb_move (m : Mask n) (t b : Time n) (D : ℕ) (g h : ℝ)
    (hd : t.val ≤ b.val + D ∧ b.val ≤ t.val + D) (hg : g ≤ h) :
    belowProb (s.law n) m t g ≤ belowProb (s.law n) m b (h + D * |log (1-s.a)|) := by
  unfold belowProb prob
  refine sum_le_sum fun y _ => ?_
  split
  · next hy =>
      refine le_of_eq (ite_eq_left ?_).symm
      intro k hk
      have h₀ := hy t le_rfl
      rcases le_total t k with htk | hkt
      · have hm : |score (s.law n) m y t - score (s.law n) m y b| ≤ D * |log (1-s.a)| := by
          rcases le_total t b with ht | ht
          · exact s.score_move ha m y t b D ht hd.2
          · rw [abs_sub_comm]; exact s.score_move ha m y b t D ht hd.1
        linarith only [hy k htk, hg, (abs_le.mp hm).2]
      · have hm := s.score_move ha m y b k D hk (le_trans hkt hd.1)
        linarith only [h₀, hg, (abs_le.mp hm).1]
  · split <;> [exact (mass_pos _ _).le; exact le_rfl]

/-- If every near peak lies in the radius-`D` record window, all near terms
share one suffix probability at the record. The other terms pay only `exp (-h)`
each. No positivity or interior-time assumption is needed on the window. -/
theorem orderedBound_near (m : Mask n) (x : Bits n) (h : ℝ) (D : ℕ)
    (hnear : ∀ t : Time n, peak (s.law n) m x - score (s.law n) m x t ≤ h →
      t.val ≤ (tau (s.law n) m x).val + D ∧ (tau (s.law n) m x).val ≤ t.val + D) :
    orderedBound (s.law n) m x ≤ peak (s.law n) m x + log
      ((2*D+1:ℝ) * belowProb (s.law n) m (tau (s.law n) m x) (h + D * |log (1-s.a)|) +
        (n+1:ℝ) * exp (-h)) := by
  let p := s.law n
  let b := tau p m x
  let P := belowProb p m b (h + D * |log (1-s.a)|)
  let near := fun t : Time n => peak p m x - score p m x t ≤ h
  have hp (t : Time n) (g : ℝ) : 0 ≤ belowProb p m t g := by
    unfold belowProb prob
    exact sum_nonneg fun _ _ => by split <;> [exact (mass_pos _ _).le; exact le_rfl]
  have hc : (univ.filter near).card ≤ 2*D+1 := by
    apply interval_card _ (b.val-D)
    intro t ht
    have hd : t.val ≤ b.val + D ∧ b.val ≤ t.val + D := hnear t (mem_filter.mp ht).2
    omega
  have ht (t : Time n) : lowLoad p m x t ≤
      exp (peak p m x) * ((if near t then P else 0) + exp (-h)) := by
    refine (lowLoad_le p m x t).trans ?_
    split
    · next hn =>
        exact mul_le_mul (exp_le_exp.mpr (score_le_peak p m x t))
          ((s.belowProb_move ha m t b D _ h (hnear t hn) hn).trans
            (le_add_of_nonneg_right (exp_pos _).le))
          (hp t _) (exp_pos _).le
    · next hn =>
        refine (mul_le_of_le_one_right (exp_pos _).le (belowProb_le_one p m t _)).trans ?_
        rw [zero_add, ← exp_add]
        unfold near at hn
        exact exp_le_exp.mpr (by linarith)
  have hu : ∑ t, lowLoad p m x t ≤ exp (peak p m x) *
      ((2*D+1:ℝ) * P + (n+1:ℝ) * exp (-h)) := by
    refine (sum_le_sum (s := univ) fun t _ => ht t).trans ?_
    rw [← mul_sum, sum_add_distrib, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul, card_univ, Time, Fintype.card_fin, Nat.cast_add,
      Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hp b _)) _) (exp_pos _).le
  have hl : 0 < ∑ t, lowLoad p m x t := sum_pos (fun t _ => lowLoad_pos p m x t) univ_nonempty
  refine (log_le_log hl hu).trans_eq ?_
  rw [log_mul (exp_pos _).ne' ((mul_pos_iff_of_pos_left (exp_pos _)).mp (hl.trans_le hu)).ne',
    log_exp]

end CriticalSource
end
end CriticalOverlap
