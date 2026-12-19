module
public import Walk

@[expose] public section
namespace CriticalOverlap.Walk
noncomputable section
open Finset Real
open scoped Classical

variable {α : Type} [Fintype α] (p : Walk α)

private lemma walk_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : p.mean f ≤ p.mean g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

private lemma walk_add (f g : α → ℝ) :
    p.mean (fun x => f x + g x) = p.mean f + p.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

private lemma walk_mul (a : ℝ) (f : α → ℝ) :
    p.mean (fun x => a * f x) = a * p.mean f := by
  simp only [mean, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private lemma walk_center (h : ℝ) : p.mean (fun x => h + p.z x) = h := by
  simp only [mean, mul_add, sum_add_distrib, ← sum_mul, p.norm, p.centered, one_mul, add_zero]

private lemma walk_variance (h : ℝ) :
    p.mean (fun x => (h + p.z x)^2) = h^2 + p.mean (fun x => p.z x ^ 2) := by
  simp only [add_sq, walk_add, walk_mul]
  simp only [mean, ← sum_mul, p.norm, p.centered, one_mul, mul_zero, add_zero]

private lemma below_dead (n : ℕ) {h : ℝ} (hh : h < 0) (x : Fin n → α) :
    p.alive n h x = 0 := by
  have hna : ¬ p.above n h x := by
    intro ha
    have := ha 0
    simp [hh.not_ge] at this
  simp [alive, hna]

private lemma initial_killed {h : ℝ} (hh : 0 ≤ h) (k : ℕ) : p.killed 0 h k = h^k := by
  simp [killed, alive, above, pos, hh]

private lemma initial_survive {h : ℝ} (hh : 0 ≤ h) : p.survive 0 h = 1 := by
  have he : p.alive 0 h = fun _ => 1 := by funext x; simp [alive, above, hh]
  rw [survive, he, avg_const]

private lemma survival_nonneg (n : ℕ) (h : ℝ) : 0 ≤ p.survive n h := by
  unfold survive avg
  exact sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => p.nonneg _)
    (by unfold alive; split <;> norm_num)

private lemma next_killed (n : ℕ) {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    p.killed (n+1) h k = p.mean (fun a => p.killed n (h + p.z a) k) := by
  rw [killed, avg_succ]
  simp only [alive_cons p n hh, pos_cons, ← add_assoc, killed]

private lemma next_survive (n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    p.survive (n+1) h = p.mean (fun a => p.survive n (h + p.z a)) := by
  rw [survive, avg_succ]
  simp only [alive_cons p n hh, survive]

/-- The killed first moment loses at most the maximum overshoot on exit.
Including the remaining reserve on live paths closes the induction. -/
theorem stopped_first : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (h : ℝ), 0 ≤ h →
    p.killed n h 1 ≤ h + K := by
  let K := 1 + ∑ a, |p.z a|
  have hk : 0 < K := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _)
  have hb (x : α) : -K ≤ p.z x := by
    have hx := single_le_sum (f := fun a => |p.z a|) (fun _ _ => abs_nonneg _) (mem_univ x)
    unfold K
    linarith [neg_abs_le (p.z x)]
  have aux (n : ℕ) (h : ℝ) (hh : 0 ≤ h) :
      p.killed n h 1 + K * p.survive n h ≤ h + K := by
    induction n generalizing h with
    | zero => simp [initial_killed p hh, initial_survive p hh]
    | succ n ih =>
      rw [next_killed p n hh, next_survive p n hh, ← walk_mul, ← walk_add]
      refine le_trans ?_ (walk_center p (h + K)).le
      apply walk_mono
      intro x
      rcases le_or_gt 0 (h + p.z x) with hx | hx
      · linarith only [ih _ hx]
      · simp only [killed, survive, funext (below_dead p n hx), zero_mul, avg_const,
          mul_zero, add_zero]
        linarith [hb x]
  exact ⟨K, hk, fun n h hh => (le_add_of_nonneg_right
    (mul_nonneg hk.le (survival_nonneg p n h))).trans (aux n h hh)⟩

private lemma first_lower (n : ℕ) (h : ℝ) : max 0 h ≤ p.killed n h 1 := by
  induction n generalizing h with
  | zero =>
    rcases le_or_gt 0 h with hh | hh
    · simp [initial_killed p hh, max_eq_right hh]
    · simp [killed, below_dead p 0 hh, max_eq_left hh.le]
  | succ n ih =>
    rcases le_or_gt 0 h with hh | hh
    · rw [max_eq_right hh, next_killed p n hh]
      exact (walk_center p h).symm.le.trans (walk_mono p fun a =>
        (le_max_right _ _).trans (ih (h + p.z a)))
    · simp [killed, below_dead p (n+1) hh, max_eq_left hh.le]

private lemma positive_step : 0 < p.mean (fun a => max 0 (p.z a)) := by
  have hnon (x : α) (_ : x ∈ univ) : 0 ≤ p.w x * max 0 (p.z x) :=
    mul_nonneg (p.nonneg x) (le_max_left _ _)
  apply lt_of_le_of_ne (sum_nonneg hnon)
  intro he
  have hz := (sum_eq_zero_iff_of_nonneg hnon).mp he.symm
  have hneg (x : α) (hx : x ∈ univ) : p.w x * p.z x ≤ 0 :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (p.nonneg x)).trans_eq (hz x hx)
  have hzero := (sum_eq_zero_iff_of_nonpos hneg).mp p.centered
  apply p.spread.ne'
  exact sum_eq_zero fun x hx => by rw [sq, ← mul_assoc, hzero x hx, zero_mul]

private def lifetime (n : ℕ) (h : ℝ) := ∑ j ∈ range n, p.survive j h

private lemma next_lifetime (n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    lifetime p (n+1) h = 1 + p.mean (fun x => lifetime p n (h + p.z x)) := by
  rw [lifetime, sum_range_succ', initial_survive p hh, add_comm]
  simp only [next_survive p _ hh, lifetime, mean, mul_sum]
  rw [sum_comm]

/-- Only steps taken while alive contribute variance. -/
private lemma second_upper (n : ℕ) (h : ℝ) :
    p.killed n h 2 ≤ h^2 + p.mean (fun a => p.z a ^ 2) * lifetime p n h := by
  have hv : 0 ≤ p.mean (fun a => p.z a ^ 2) := p.spread.le
  induction n generalizing h with
  | zero =>
    rcases le_or_gt 0 h with hh | hh
    · simp [initial_killed p hh, lifetime]
    · simp [killed, below_dead p 0 hh, lifetime, sq_nonneg]
  | succ n ih =>
    rcases le_or_gt 0 h with hh | hh
    · rw [next_killed p n hh, next_lifetime p n hh]
      refine (walk_mono p (fun a => ih (h + p.z a))).trans ?_
      rw [walk_add, walk_mul, walk_variance]
      exact le_of_eq (by ring)
    · have hl : 0 ≤ lifetime p (n+1) h := sum_nonneg fun j _ => survival_nonneg p j h
      simp only [killed, below_dead p (n+1) hh, zero_mul, avg_const]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hv hl)

private lemma lifetime_bound (C : ℝ) (hC : 0 < C)
    (hu : ∀ n : ℕ, p.survive n 0 * √n ≤ C) (n : ℕ) :
    lifetime p (n+1) 0 ≤ (1 + 2*C) * √(n+1:ℝ) := by
  have step (j : ℕ) : p.survive (j+1) 0 ≤ 2*C * (√(↑(j+1) : ℝ) - √j) := by
    let a := √(↑(j+1) : ℝ)
    let b := √(j:ℝ)
    have ha : a^2 = j + (1 : ℝ) := by
      unfold a
      rw [sq_sqrt (by positivity), Nat.cast_succ]
    have hb : b^2 = j := sq_sqrt (by positivity)
    have hab : b ≤ a := sqrt_le_sqrt (by exact_mod_cast Nat.le_succ j)
    have hd : (a+b) * (a-b) = 1 := by nlinarith
    calc
      _ = (p.survive (j+1) 0 * (a+b)) * (a-b) := by rw [mul_assoc, hd, mul_one]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hab)
        have ht : p.survive (j+1) 0 * a ≤ C := hu (j+1)
        nlinarith [mul_le_mul_of_nonneg_left hab (survival_nonneg p (j+1) 0)]
  have hs := sum_le_sum (s := range n) fun j _ => step j
  rw [← mul_sum, sum_range_sub (fun j : ℕ => √(j:ℝ)), Nat.cast_zero, sqrt_zero, sub_zero] at hs
  rw [lifetime, sum_range_succ', initial_survive p le_rfl]
  have h1 : 1 ≤ √(n+1:ℝ) := by
    simpa only [sqrt_one] using sqrt_le_sqrt (show 1 ≤ (n:ℝ)+1 by simp)
  have hn : √(n:ℝ) ≤ √(n+1:ℝ) := sqrt_le_sqrt (by linarith)
  linarith [mul_le_mul_of_nonneg_left hn hC.le]

private lemma killed_cauchy (n : ℕ) : p.killed n 0 1 ^ 2 ≤ p.survive n 0 * p.killed n 0 2 := by
  have hw (x : Fin n → α) : 0 ≤ ∏ i, p.w (x i) := prod_nonneg fun _ _ => p.nonneg _
  have ha (x : Fin n → α) : 0 ≤ p.alive n 0 x := by unfold alive; split <;> norm_num
  unfold killed survive avg
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun x _ => mul_nonneg (hw x) (ha x)
  · exact fun x _ => mul_nonneg (hw x) (mul_nonneg (ha x) (sq_nonneg _))
  · intro x _; exact le_of_eq (by ring)

/-- A one-sided upper estimate implies the matching lower order, without
any arithmetic or symmetry assumption on the step distribution. -/
theorem survival_lower (C : ℝ) (hC : 0 < C)
    (hu : ∀ n : ℕ, p.survive n 0 * Real.sqrt n ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ p.survive (n+1) 0 * Real.sqrt (n+1:ℝ) := by
  let a := p.mean (fun x => max 0 (p.z x))
  let v := p.mean (fun x => p.z x ^ 2)
  have ha : 0 < a := positive_step p
  have hv : 0 < v := p.spread
  refine ⟨a^2 / (v * (1 + 2*C)), by positivity, ?_⟩
  intro n
  have hf : a ≤ p.killed (n+1) 0 1 := by
    rw [next_killed p n le_rfl]
    simpa only [zero_add] using (walk_mono p (fun x => first_lower p n (p.z x)))
  have hs : p.killed (n+1) 0 2 ≤ v * ((1 + 2*C) * √(n+1:ℝ)) := by
    have hb := second_upper p (n+1) 0
    rw [zero_pow (by decide : 2 ≠ 0), zero_add] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (lifetime_bound p C hC hu n) hv.le)
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ p.killed (n+1) 0 1 ^ 2 := pow_le_pow_left₀ ha.le hf 2
    _ ≤ _ := killed_cauchy p (n+1)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hs (survival_nonneg p (n+1) 0)).trans_eq (by ring)

end
end CriticalOverlap.Walk
