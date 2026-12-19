module
public import PeakVisits

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset
open scoped Classical

namespace Walk
variable {α : Type} [Fintype α] (p : Walk α)

private lemma survival_prefix_le {n R : ℕ} (hn : R ≤ n) {u H : ℝ} (hu : u ≤ H) :
    p.survive n u ≤ p.survive R H := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [survive, avg, ← Equiv.sum_comp (Fin.appendEquiv R m), Fintype.sum_prod_type,
    survive, avg]
  refine sum_le_sum fun x _ => ?_
  conv_rhs => rw [← p.avg_const m (p.alive R H x), avg, mul_sum]
  refine sum_le_sum fun y _ => ?_
  change (∏ i, p.w (Fin.append x y i)) * p.alive (R+m) u (Fin.append x y) ≤ _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (prod_nonneg fun _ _ => p.nonneg _)) (prod_nonneg fun _ _ => p.nonneg _)
  have hp (ha : p.above (R+m) u (Fin.append x y)) : p.above R H x := by
    intro t
    have ht := ha ⟨t.val, by omega⟩
    have hl (i : Fin m) : ¬ R + i.val < t.val := by omega
    rw [sum_filter, Fin.sum_univ_add] at ht
    rw [sum_filter]
    apply le_trans _ (add_le_add_left hu _)
    simpa [hl] using ht
  unfold alive
  split_ifs with ha hb <;> first | exact le_rfl | exact zero_le_one | exact (hb (hp ha)).elim

/-- Starting with headroom `u`, survive and visit the closed band `[0,H]`
with at least `R` steps remaining, no earlier than `D`. -/
private def bandVisit (n D R : ℕ) (u H : ℝ) (x : Fin n → α) : Prop :=
  p.above n u x ∧ ∃ t : Time n, D ≤ t.val ∧ t.val + R ≤ n ∧
    u + (∑ i : Fin n with i.val < t.val, p.z (x i)) ≤ H

private lemma bandVisit_tail {n D R : ℕ} {u H : ℝ} {a : α} {x : Fin n → α}
    (skip : ¬ (D = 0 ∧ u ≤ H)) (hv : p.bandVisit (n+1) D R u H (Fin.cons a x)) :
    p.bandVisit n (D-1) R (u + p.z a) H x := by
  obtain ⟨ha, t, hd, hr, ht⟩ := hv
  refine ⟨((p.above_cons n u a x).mp ha).2, ?_⟩
  cases t using Fin.cases with
  | zero =>
    simp at hd ht
    exact (skip ⟨hd, ht⟩).elim
  | succ t =>
    rw [Fin.val_succ] at hd hr
    refine ⟨t, by omega, by omega, ?_⟩
    rw [sum_filter, Fin.sum_univ_succ] at ht
    rw [sum_filter]
    simpa [add_assoc] using ht

private lemma bandVisit_le (n D R : ℕ) (u H : ℝ) :
    p.avg n (fun x => if p.bandVisit n D R u H x then 1 else 0) ≤
      p.survive D u * p.survive R H := by
  have nonneg (k : ℕ) (v : ℝ) : 0 ≤ p.survive k v := by
    rw [← p.avg_const k 0]
    exact p.avg_mono fun x => by unfold alive; split <;> norm_num
  induction n using Nat.strong_induction_on generalizing D u
  rename_i n ih
  by_cases possible : D + R ≤ n ∧ 0 ≤ u
  swap
  · have empty (x) : ¬ p.bandVisit n D R u H x := by
      rintro ⟨ha,t,hd,hr,-⟩
      exact possible ⟨by omega, by simpa using ha 0⟩
    simp only [ite_eq_right (empty _), avg_const]
    exact mul_nonneg (nonneg _ _) (nonneg _ _)
  obtain ⟨hn, hu⟩ := possible
  have h₀ : p.survive 0 u = 1 := by
    have he : p.alive 0 u = fun _ => 1 := by funext x; simp [alive, above, hu]
    rw [survive, he, avg_const]
  by_cases hit : D = 0 ∧ u ≤ H
  · obtain ⟨rfl, hH⟩ := hit
    rw [h₀, one_mul]
    refine le_trans ?_ (p.survival_prefix_le (n := n) (by omega) hH)
    apply avg_mono
    intro x
    unfold alive
    split_ifs with hv ha <;> first | exact le_rfl | exact zero_le_one | exact (ha hv.1).elim
  cases n with
  | zero =>
    have hd : D = 0 := by omega
    have empty (x) : ¬ p.bandVisit 0 D R u H x := by
      rintro ⟨-, t, -, -, ht⟩
      exact hit ⟨hd, by simpa using ht⟩
    simp only [ite_eq_right (empty _), avg_const]
    exact mul_nonneg (nonneg _ _) (nonneg _ _)
  | succ n =>
    rw [avg_succ]
    calc
      _ ≤ p.mean (fun a => p.survive (D-1) (u + p.z a) * p.survive R H) := by
        refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (p.nonneg a)
        refine le_trans ?_ (ih n (by omega) (D-1) (u + p.z a))
        apply avg_mono
        intro x
        split_ifs with hv ht <;> first | exact le_rfl | exact zero_le_one |
          exact (ht (p.bandVisit_tail hit hv)).elim
      _ ≤ _ := by
        simp only [mean, ← mul_assoc, ← sum_mul]
        apply mul_le_mul_of_nonneg_right _ (nonneg _ _)
        cases D with
        | zero =>
          rw [h₀, ← p.norm]
          refine sum_le_sum fun a _ => mul_le_of_le_one_right (p.nonneg a) ?_
          rw [← p.avg_const 0 1]
          exact p.avg_mono fun x => by unfold alive; split <;> norm_num
        | succ D =>
          simp only [Nat.succ_sub_one, survive, avg_succ, alive_cons p D hu, mean, le_refl]

/-- The first return to prefix position at most `h` after delay `D` leaves
`R` fresh steps starting at headroom at most `2*h`. Equality counts as a hit. -/
theorem return_bound (n D R : ℕ) (h : ℝ) :
    p.avg n (fun x => if p.above n h x ∧ ∃ t : Time n, D ≤ t.val ∧ t.val + R ≤ n ∧
      (∑ i : Fin n with i.val < t.val, p.z (x i)) ≤ h then 1 else 0) ≤
        p.survive D h * p.survive R (2*h) := by
  simpa only [bandVisit, two_mul, add_le_add_iff_left] using p.bandVisit_le n D R h (2*h)

end Walk
end
end CriticalOverlap
