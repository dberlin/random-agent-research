module
public import RecordRate

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset Real
open scoped Classical

namespace Walk
variable {α : Type} [Fintype α] (p : Walk α)

/-- Distance above the minimum over the entire walk, measured at time `t`. -/
def peakGap (n : ℕ) (t : Time n) (x : Fin n → α) :=
  p.reversedSign.maxPos n x + ∑ i : Fin n with i.val < t.val, p.z (x i)

lemma peakGap_le_iff (n : ℕ) (t : Time n) (x : Fin n → α) (h : ℝ) :
    p.peakGap n t x ≤ h ↔ p.above n (h - ∑ i : Fin n with i.val < t.val, p.z (x i)) x := by
  rw [peakGap, ← le_sub_iff_add_le, maxPos_le_iff]
  simp only [reversedSign, sum_neg_distrib, above, ← sub_neg_eq_add, sub_nonneg]

private lemma reverse_prefix (a : ℕ) (t : Time a) (f : Fin a → ℝ) :
    (∑ i : Fin a with i.val < t.val, f i.rev) +
      (∑ i : Fin a with i.val < t.rev.val, f i) = ∑ i, f i := by
  rw [sum_filter, ← Equiv.sum_comp Fin.revPerm, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  change (if i.rev.val < t.val then f i.rev.rev else 0) + _ = _
  rw [Fin.rev_rev]
  have h : i.rev.val < t.val ↔ ¬ i.val < t.rev.val := by
    rw [Fin.val_rev, Fin.val_rev]
    omega
  by_cases hi : i.val < t.rev.val <;> simp [-Fin.val_rev, h, hi]

lemma peakGap_append (a b : ℕ) (x : Fin a → α) (y : Fin b → α) (h : ℝ) :
    p.peakGap (a+b) ⟨a, by omega⟩ (Fin.append x y) ≤ h ↔
      p.reversedSign.above a h (fun i => x i.rev) ∧ p.above b h y := by
  have left (t : Time a) : (∑ i : Fin (a+b) with i.val < t.val, p.z (Fin.append x y i)) =
      ∑ i : Fin a with i.val < t.val, p.z (x i) := by
    have hl (i : Fin b) : ¬ a + i.val < t.val := by omega
    rw [sum_filter, Fin.sum_univ_add, sum_filter]
    simp [hl]
  have right (t : Time b) : (∑ i : Fin (a+b) with i.val < a + t.val, p.z (Fin.append x y i)) =
      p.pos a x + ∑ i : Fin b with i.val < t.val, p.z (y i) := by
    have hr (i : Fin a) : i.val < a + t.val := by omega
    rw [sum_filter, Fin.sum_univ_add, sum_filter]
    simp [hr, pos]
  have cut := left (Fin.last a)
  simp only [Fin.val_last, Fin.isLt, filter_true] at cut
  rw [peakGap_le_iff]
  simp only [above, reversedSign, sum_neg_distrib, cut]
  constructor
  · intro hu
    constructor
    · intro t
      have ht := hu ⟨t.rev.val, by omega⟩
      dsimp only at ht
      rw [left] at ht
      linarith only [ht, reverse_prefix a t (fun i => p.z (x i))]
    · intro t
      have ht := hu ⟨a+t.val, by omega⟩
      dsimp only at ht
      rw [right, pos] at ht
      linarith only [ht]
  · rintro ⟨hl,hr⟩ t
    rcases le_total t.val a with ht | ht
    · let u : Time a := ⟨t.val, by omega⟩
      have he := reverse_prefix a u.rev (fun i => p.z (x i))
      rw [Fin.rev_rev] at he
      rw [left u]
      linarith only [hl u.rev, he]
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht
      let u : Time b := ⟨k, by omega⟩
      rw [hk, right u, pos]
      linarith only [hr u]

/-- At a fixed time the distances to the minimum on either side are independent.
The left block uses reversed order and opposite increments, including ties. -/
theorem peakGap_survival (n : ℕ) (t : Time n) (h : ℝ) :
    p.avg n (fun x => if p.peakGap n t x ≤ h then 1 else 0) =
      p.reversedSign.survive t.val h * p.survive (n-t.val) h := by
  obtain ⟨a,ha⟩ := t
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ ha)
  subst n
  dsimp only
  rw [Nat.add_sub_cancel_left]
  let rev : Equiv.Perm (Fin a → α) :=
    ⟨fun x i => x i.rev, fun x i => x i.rev, by intro x; funext i; simp,
      by intro x; funext i; simp⟩
  rw [avg, ← Equiv.sum_comp (Fin.appendEquiv a b), Fintype.sum_prod_type]
  conv_rhs => rw [survive, avg, ← Equiv.sum_comp rev, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have hw : (∏ i, p.reversedSign.w (rev x i)) = ∏ i, p.w (x i) :=
    Equiv.prod_comp Fin.revPerm (fun i => p.w (x i))
  rw [hw, survive, avg, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change (∏ i, p.w (Fin.append x y i)) *
    (if p.peakGap (a+b) ⟨a, ha⟩ (Fin.append x y) ≤ h then 1 else 0) = _
  rw [Fin.prod_univ_add]
  change _ = (∏ i, p.w (x i)) * p.reversedSign.alive a h (fun i => x i.rev) *
    ((∏ i, p.w (y i)) * p.alive b h y)
  by_cases hx : p.reversedSign.above a h (fun i => x i.rev) <;>
    by_cases hy : p.above b h y <;> simp [peakGap_append, alive, hx, hy]

/-- Uniform upper envelope, including the empty block. -/
theorem half_line_succ : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h : ℝ), 0 ≤ h →
    p.survive n h * √(n+1:ℝ) ≤ C*(1+h) := by
  obtain ⟨C,hC,hu⟩ := p.half_line
  refine ⟨C+1,by positivity,fun n h hh => ?_⟩
  have h₀ : 0 ≤ p.survive n h := by
    rw [← p.avg_const n 0]
    exact p.avg_mono fun x => by unfold alive; split <;> norm_num
  have h₁ : p.survive n h ≤ 1 := by
    rw [← p.avg_const n 1]
    exact p.avg_mono fun x => by unfold alive; split <;> norm_num
  have hs : √(n+1:ℝ) ≤ √(n:ℝ)+1 := by
    rw [sqrt_le_left (by positivity)]
    nlinarith [sq_sqrt (Nat.cast_nonneg n), sqrt_nonneg (n:ℝ)]
  linarith only [hu n h hh, h₁, hh, mul_le_mul_of_nonneg_left hs h₀]

private lemma band_sum (r : ℝ) (hr : 0 < r) (N : ℕ) :
    (∑ k ∈ range N, exp (-r*k) * (1+((k:ℝ)+1))^2) ≤
      (4/r+2)^2 / (1 - exp (-r/2)) := by
  have hq : exp (-r/2) < 1 := exp_lt_one_iff.mpr (by linarith)
  calc
    _ ≤ ∑ k ∈ range N, (4/r+2)^2 * exp (-r/2)^k := by
      refine sum_le_sum fun k _ => ?_
      have hk : 1+((k:ℝ)+1) ≤ (4/r+2) * exp (r*k/4) := by
        have hu := mul_le_mul_of_nonneg_left (add_one_le_exp (r*k/4))
          (show 0 ≤ 4/r+2 by positivity)
        apply le_trans _ hu
        field_simp
        nlinarith [mul_nonneg (sq_nonneg r) (Nat.cast_nonneg (α := ℝ) k)]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk 2)
        (exp_pos _).le).trans_eq ?_
      rw [mul_pow, ← exp_nat_mul, ← exp_nat_mul, mul_left_comm, ← exp_add]
      push_cast
      ring_nf
    _ ≤ _ := by
      rw [← mul_sum, le_div_iff₀ (sub_pos.mpr hq), mul_assoc]
      apply mul_le_of_le_one_right (sq_nonneg _)
      linarith only [geom_sum_mul (exp (-r/2)) N, pow_nonneg (exp_pos (-r/2)).le N]

/-- The pointwise-in-time exponential estimate retains both endpoint factors. -/
theorem peakGap_exp (r : ℝ) (hr : 0 < r) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (t : Time n),
    p.avg n (fun x => exp (-r * p.peakGap n t x)) * √(t.val+1:ℝ) *
      √((n-t.val:ℕ)+1:ℝ) ≤ C := by
  obtain ⟨A,hA,h₁⟩ := p.reversedSign.half_line_succ
  obtain ⟨B,hB,h₂⟩ := p.half_line_succ
  have hq : exp (-r/2) < 1 := exp_lt_one_iff.mpr (by linarith)
  refine ⟨A*B*((4/r+2)^2 / (1 - exp (-r/2))), by have := sub_pos.mpr hq; positivity,
    fun n t => ?_⟩
  let N := (univ : Finset (Fin n → α)).sup (fun x => ⌊p.peakGap n t x⌋₊) + 1
  have he (x : Fin n → α) : exp (-r * p.peakGap n t x) ≤ ∑ k ∈ range N,
      exp (-r*k) * (if p.peakGap n t x ≤ (k:ℝ)+1 then 1 else 0) := by
    have h₀ : 0 ≤ p.peakGap n t x := by
      have ht := ((p.peakGap_le_iff n t x _).mp le_rfl) t
      linarith only [ht]
    have hm : ⌊p.peakGap n t x⌋₊ ∈ range N :=
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun y => ⌊p.peakGap n t y⌋₊) (mem_univ x)))
    apply le_trans _ (single_le_sum (fun k _ => by split <;> positivity) hm)
    rw [ite_eq_left (Nat.lt_floor_add_one _).le, mul_one]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.floor_le h₀) (by linarith))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (p.avg_mono he)
    (sqrt_nonneg _)) (sqrt_nonneg _)).trans ?_
  have swap (f : ℕ → (Fin n → α) → ℝ) :
      p.avg n (fun x => ∑ k ∈ range N, f k x) = ∑ k ∈ range N, p.avg n (f k) := by
    simp only [avg, mul_sum]
    rw [sum_comm]
  rw [swap (fun k x => exp (-r*k) * (if p.peakGap n t x ≤ (k:ℝ)+1 then 1 else 0)),
    sum_mul, sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (band_sum r hr N) (by positivity : 0 ≤ A*B))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [avg_mul, peakGap_survival]
  have h₀ : 0 ≤ p.survive (n-t.val) ((k:ℝ)+1) := by
    rw [← p.avg_const (n-t.val) 0]
    exact p.avg_mono fun x => by unfold alive; split <;> norm_num
  have hb := mul_le_mul (h₁ t.val ((k:ℝ)+1) (by positivity))
    (h₂ (n-t.val) ((k:ℝ)+1) (by positivity)) (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hb (exp_pos (-r*k)).le]

end Walk

lemma inverse_root_sum (n : ℕ) :
    ∑ j ∈ range (n+1), (√(j+1:ℝ))⁻¹ ≤ 2 * √(n+1:ℝ) := by
  have step (j : ℕ) : (√(j+1:ℝ))⁻¹ ≤ 2 * (√(↑(j+1) : ℝ) - √j) := by
    have hle : √(j:ℝ) ≤ √(j+1:ℝ) := sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)
    have hd : (√(j+1:ℝ) + √(j:ℝ)) * (√(j+1:ℝ) - √(j:ℝ)) = 1 := by
      rw [← sq_sub_sq, sq_sqrt (by positivity), sq_sqrt (by positivity)]
      ring
    rw [Nat.cast_succ, inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [hd, mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hle)]
  refine (sum_le_sum (s := range (n+1)) fun j _ => step j).trans_eq ?_
  rw [← mul_sum, sum_range_sub (fun j : ℕ => √(j:ℝ)), Nat.cast_zero, sqrt_zero, sub_zero,
    Nat.cast_succ]

/-- A discrete arcsine envelope has bounded total mass at every horizon. -/
theorem arcsine_sum_le (n : ℕ) (f : Time n → ℝ) (C : ℝ) (hC : 0 < C)
    (hf : ∀ t, f t * √(t.val+1:ℝ) * √((n-t.val:ℕ)+1:ℝ) ≤ C) :
    ∑ t, f t ≤ 4*C := by
  let g := fun j : ℕ => (√(j+1:ℝ))⁻¹
  have hleft : ∑ t : Time n, g t.val ≤ 2 * √(n+1:ℝ) := by
    rw [Fin.sum_univ_eq_sum_range g (n+1)]
    exact inverse_root_sum n
  have hright : ∑ t : Time n, g (n-t.val) ≤ 2 * √(n+1:ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => g (n-i)) (n+1)]
    exact (sum_range_reflect g (n+1)).le.trans (inverse_root_sum n)
  apply le_of_mul_le_mul_right _ (show 0 < √(n+1:ℝ) by positivity)
  rw [sum_mul]
  calc
    _ ≤ ∑ t : Time n, C * (g t.val + g (n-t.val)) := by
      refine sum_le_sum fun t _ => ?_
      have hs : √(n+1:ℝ) ≤ √(t.val+1:ℝ) + √((n-t.val:ℕ)+1:ℝ) := by
        have he : (t.val:ℝ) + (n-t.val:ℕ) = n := by
          exact_mod_cast Nat.add_sub_of_le (Nat.le_of_lt_succ t.isLt)
        rw [sqrt_le_left (by positivity), add_sq, sq_sqrt (by positivity),
          sq_sqrt (by positivity)]
        linarith only [he, show 0 ≤ 2*√(t.val+1:ℝ)*√((n-t.val:ℕ)+1:ℝ) by positivity]
      unfold g
      rcases le_total (f t) 0 with ht | ht
      · exact (mul_nonpos_of_nonpos_of_nonneg ht (sqrt_nonneg _)).trans (by positivity)
      refine (mul_le_mul_of_nonneg_left hs ht).trans ?_
      rw [mul_add, mul_add, ← div_eq_mul_inv, ← div_eq_mul_inv, add_comm (C / _)]
      refine add_le_add ?_ ?_ <;> rw [le_div_iff₀ (by positivity)] <;> linarith only [hf t]
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      linarith only [mul_le_mul_of_nonneg_left (add_le_add hleft hright) hC.le]

namespace CriticalSource

lemma peakGap_letters (s : CriticalSource) (n : ℕ) (m : Mask n) (x : Bits n) (t : Time n) :
    s.walk.peakGap n t (letters n m x) = peak (s.law n) m x - score (s.law n) m x t := by
  have he : s.walk.reversedSign.maxPos n (letters n m x) = peak (s.law n) m x := by
    have hi (u : Time n) :
        (∑ i : Fin n with i.val < u.val, s.walk.reversedSign.z (letters n m x i)) =
          score (s.law n) m x u := by
      simp only [Walk.reversedSign, sum_neg_distrib, prefix_steps, neg_neg]
    apply le_antisymm
    · apply (s.walk.reversedSign.maxPos_le_iff _ _ _).mpr
      intro u; rw [hi]; exact score_le_peak _ _ _ _
    · have hh := (s.walk.reversedSign.maxPos_le_iff n (letters n m x) _).mp le_rfl
      specialize hh (tau (s.law n) m x)
      rw [hi] at hh
      exact hh
  rw [Walk.peakGap, he, prefix_steps, sub_eq_add_neg]

/-- Exponential occupation of the neighborhood of the global peak is uniformly
bounded, with no dependence on the length of the source word. -/
theorem peak_visits (s : CriticalSource) : ∃ C : ℝ, 0 < C ∧ ∀ n,
    average (s.mask n) (fun m => expect (s.law n) (fun x => ∑ t : Time n,
      exp ((score (s.law n) m x t - peak (s.law n) m x) / 2))) ≤ C := by
  obtain ⟨C,hC,hu⟩ := s.walk.peakGap_exp (1/2) (by norm_num)
  refine ⟨4*C, by positivity, fun n => ?_⟩
  let f := fun (t : Time n) (x : Fin n → Bool × Bool) => exp (-(1/2) * s.walk.peakGap n t x)
  apply le_trans _ (arcsine_sum_le n (fun t => s.walk.avg n (f t)) C hC (hu n))
  refine le_of_eq ?_
  have hs : (∑ t, s.walk.avg n (f t)) = s.walk.avg n (fun x => ∑ t, f t x) := by
    simp only [Walk.avg, mul_sum]
    rw [sum_comm]
  rw [hs, ← average_letters]
  refine congrArg (average (s.mask n)) (funext fun m => congrArg (expect (s.law n))
    (funext fun x => sum_congr rfl fun t _ => ?_))
  unfold f
  rw [peakGap_letters]
  congr 1
  ring

end CriticalSource
end
end CriticalOverlap
