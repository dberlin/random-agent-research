module
public import Walk

@[expose] public section
namespace CriticalOverlap.Walk
noncomputable section
open Finset Real

variable {α : Type} [Fintype α] (p : Walk α)

private lemma step_add (f g : α → ℝ) :
    p.mean (fun a => f a + g a) = p.mean f + p.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

private lemma step_const (c : ℝ) : p.mean (fun _ => c) = c := by
  rw [mean, ← sum_mul, p.norm, one_mul]

private lemma step_scale (f : α → ℝ) (a b : ℝ) :
    p.mean (fun x => a * f x * b) = a * b * p.mean f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma pos_mean (n : ℕ) : p.avg n (p.pos n) = 0 := by
  induction n with
  | zero =>
    change p.avg 0 (fun x => p.pos 0 x) = 0
    simp [pos]
  | succ n ih =>
    rw [avg_succ]
    simp only [pos_cons, avg_add, avg_const, ih, add_zero]
    exact p.centered

/-- Adding an independent first increment contributes exactly its variance. -/
private lemma add_step_square (n : ℕ) (g : (Fin n → α) → ℝ) :
    p.mean (fun a => p.avg n (fun x => (p.z a + g x)^2)) =
      p.mean (fun a => p.z a ^ 2) + p.avg n (fun x => g x ^ 2) := by
  simp only [add_sq, avg_add, avg_const, avg_mul, step_add, step_const]
  rw [step_scale p p.z, show p.mean p.z = 0 from p.centered, mul_zero, add_zero]

theorem pos_square (n : ℕ) :
    p.avg n (fun x => p.pos n x ^ 2) = n * p.mean (fun a => p.z a ^ 2) := by
  induction n with
  | zero => simp [pos]
  | succ n ih =>
    rw [avg_succ]
    simp only [pos_cons, add_step_square, ih, Nat.cast_succ]
    ring

theorem pos_fourth (n : ℕ) : p.avg n (fun x => p.pos n x ^ 4) =
    n * p.mean (fun a => p.z a ^ 4) + 3 * n * (n - 1 : ℝ) * p.mean (fun a => p.z a ^ 2) ^ 2 := by
  induction n with
  | zero => simp [pos]
  | succ n ih =>
    have expand (a : α) (x : Fin n → α) : (p.z a + p.pos n x)^4 =
        p.z a ^ 4 + (4 * p.z a ^ 3) * p.pos n x + (6 * p.z a ^ 2) * p.pos n x ^ 2 +
        (4 * p.z a) * p.pos n x ^ 3 + p.pos n x ^ 4 := by ring
    rw [avg_succ]
    simp only [pos_cons, expand, avg_add, avg_const, avg_mul, pos_mean, pos_square, ih,
      mul_zero, add_zero, step_add, step_const, Nat.cast_succ]
    rw [step_scale p (fun a => p.z a ^ 2), step_scale p p.z, show p.mean p.z = 0 from p.centered]
    ring

private lemma interpolate (t x : ℝ) (ht : 0 ≤ t) :
    t^2 * x^2 ≤ 2*t^3 * max 0 x + (-t^3) * x + x^4 := by
  have hx : |x| ≤ 2 * max 0 x - x := by
    have h₁ := le_max_left (0 : ℝ) x
    have h₂ := le_max_right (0 : ℝ) x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have aux : t^2 * x^2 ≤ t^3 * |x| + x^4 := by
    rcases le_total |x| t with h | h
    · have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ t^2 * |x| by positivity)
      rw [mul_assoc, ← sq, sq_abs] at hm
      linarith only [hm, show 0 ≤ x^4 by positivity]
    · have hm := pow_le_pow_left₀ ht h 2
      rw [sq_abs] at hm
      linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg x), show 0 ≤ t^3 * |x| by positivity]
  linarith only [aux, mul_le_mul_of_nonneg_left hx (show 0 ≤ t^3 by positivity)]

/-- Uniform lower bound for the expected positive part, using only four moments. -/
theorem endpoint : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
    c * Real.sqrt n ≤ p.avg n (fun x => max 0 (p.pos n x)) := by
  let v := p.mean (fun a => p.z a ^ 2)
  let D := p.mean (fun a => p.z a ^ 4) + 3 * v ^ 2
  have hv : 0 < v := p.spread
  have h4 : 0 ≤ p.mean (fun a => p.z a ^ 4) :=
    sum_nonneg fun a _ => mul_nonneg (p.nonneg a) (by positivity)
  have hD : 0 < D := by unfold D; positivity
  let b := Real.sqrt ((D + 1) / v)
  have hb : 0 < b := by unfold b; positivity
  have hb2 : b ^ 2 * v = D + 1 := by
    unfold b; rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hv.ne']
  refine ⟨1 / (2 * b ^ 3), by positivity, fun n => ?_⟩
  by_cases h : n = 0
  · simp [h, pos]
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  let s := Real.sqrt (n:ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = n := Real.sq_sqrt (by positivity)
  have hbound : p.avg n (fun x => p.pos n x ^ 4) ≤ (n:ℝ)^2 * D := by
    rw [pos_fourth]; unfold D v
    linarith only [mul_nonneg (show 0 ≤ (n:ℝ)^2 - n by nlinarith) h4,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (p.mean (fun a => p.z a ^ 2)))]
  have he := p.avg_mono (n := n) (fun x => interpolate (b*s) (p.pos n x) (by positivity))
  rw [avg_mul, avg_add, avg_add, avg_mul, avg_mul, pos_mean, pos_square, mul_zero, add_zero] at he
  have heq : (b*s)^2 * (n * v) = (n:ℝ)^2 * (D+1) := by
    rw [mul_pow, hs2, ← hb2]; ring
  rw [heq] at he
  apply le_of_mul_le_mul_left _ (show 0 < 2*(b*s)^3 by positivity)
  have ident : 2*(b*s)^3 * (1 / (2*b^3) * s) = (n:ℝ)^2 := by
    rw [← hs2]; field_simp
  rw [ident]; linarith only [he, hbound]

/-- Largest partial sum, including the empty prefix. -/
def maxPos (n : ℕ) (x : Fin n → α) :=
  univ.sup' univ_nonempty (fun t : Fin (n+1) => ∑ i : Fin n with i.val < t.val, p.z (x i))

lemma maxPos_le_iff (n : ℕ) (x : Fin n → α) (h : ℝ) :
    p.maxPos n x ≤ h ↔ ∀ t : Fin (n+1), (∑ i : Fin n with i.val < t.val, p.z (x i)) ≤ h := by
  simp [maxPos, sup'_le_iff]

lemma maxPos_cons (n : ℕ) (a : α) (x : Fin n → α) :
    p.maxPos (n+1) (Fin.cons a x) = max 0 (p.z a + p.maxPos n x) := by
  suffices he : ∀ h, p.maxPos (n+1) (Fin.cons a x) ≤ h ↔ max 0 (p.z a + p.maxPos n x) ≤ h from
    le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)
  intro h
  rw [maxPos_le_iff, Fin.forall_fin_succ, max_le_iff, ← le_sub_iff_add_le', maxPos_le_iff]
  simp only [Fin.val_zero, Nat.not_lt_zero, filter_false, sum_empty]
  refine and_congr_right fun _ => forall_congr' fun t => ?_
  rw [sum_filter, Fin.sum_univ_succ, sum_filter, le_sub_iff_add_le']
  simp

/-- Clip at zero after prepending the first step. Clipping can only decrease
its square, and independence cancels the cross term against the future maximum. -/
theorem maxPos_square_le (n : ℕ) :
    p.avg n (fun x => p.maxPos n x ^ 2) ≤ n * p.mean (fun a => p.z a ^ 2) := by
  induction n with
  | zero =>
    have he (x : Fin 0 → α) : p.maxPos 0 x = 0 := by simp [maxPos]
    simp [he]
  | succ n ih =>
    rw [avg_succ]
    calc
      _ ≤ p.mean (fun a => p.avg n (fun x => (p.z a + p.maxPos n x)^2)) := by
        refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (p.avg_mono fun x => ?_) (p.nonneg a)
        rw [maxPos_cons]
        rcases le_total 0 (p.z a + p.maxPos n x) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h, zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _
      _ ≤ _ := by rw [add_step_square, Nat.cast_succ]; linarith only [ih]

end
end CriticalOverlap.Walk
