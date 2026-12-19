module
public import Source
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace CriticalMemory
noncomputable section

variable (p : Source)

def total (xs : Word) := (xs.map (z p)).sum

theorem variance_pos : 0 < variance p := by
  unfold variance mean
  refine Finset.sum_pos' (fun x _ => mul_nonneg (mass_pos p x).le (sq_nonneg (z p x))) ?_
  refine ⟨(false,false), Finset.mem_univ _, mul_pos (mass_pos p _) (sq_pos_of_ne_zero ?_)⟩
  simpa [z, fac, wt] using (Real.log_neg p.ha p.ha').ne

variable (hc : mean p (z p) = 0)
include hc

lemma total_mean (n : ℕ) : expect p n (total p) = 0 := by
  induction n with
  | zero => simp [expect,total]
  | succ n ih =>
    rw [expect]
    have add (x : Letter) : (fun xs => total p (x :: xs)) = fun xs => z p x + total p xs := by
      funext xs; simp [total]
    simp only [add,expect_add,expect_const,ih,add_zero,hc]

lemma total_square (n : ℕ) : expect p n (fun xs => total p xs ^ 2) = n * variance p := by
  induction n with
  | zero => simp [expect, total]
  | succ n ih =>
    have expand (x : Letter) : (fun xs => total p (x :: xs) ^ 2) =
        fun xs => z p x ^ 2 + (2 * z p x) * total p xs + total p xs ^ 2 := by
      funext xs; simp only [total, List.map_cons,List.sum_cons]; ring
    rw [expect]
    simp only [expand, expect_add, expect_const, expect_mul, total_mean p hc, ih, mul_zero,
      add_zero, mean_add, mean_const, Nat.cast_succ]
    unfold variance; ring

lemma total_fourth (n : ℕ) : expect p n (fun xs => total p xs ^ 4) =
    n * mean p (fun x => z p x ^ 4) + 3 * n * (n - 1 : ℝ) * variance p ^ 2 := by
  induction n with
  | zero => simp [expect, total]
  | succ n ih =>
    have expand (x : Letter) : (fun xs => total p (x :: xs) ^ 4) = fun xs =>
        z p x ^ 4 + (4 * z p x ^ 3) * total p xs + (6 * z p x ^ 2) * total p xs ^ 2 +
        (4 * z p x) * total p xs ^ 3 + total p xs ^ 4 := by
      funext xs; simp only [total, List.map_cons,List.sum_cons]; ring
    rw [expect]
    simp only [expand, expect_add, expect_const, expect_mul, total_mean p hc,
      total_square p hc, ih, mul_zero, add_zero, mean_add, mean_const, Nat.cast_succ]
    have shift (f : Letter → ℝ) (a b : ℝ) :
        mean p (fun x => a * f x * b) = a * b * mean p f := by
      rw [← mean_mul]; congr 1; funext x; ring
    rw [shift (fun x => z p x ^ 2), shift (z p), hc]
    unfold variance; ring

/-- A fourth-moment estimate avoids any appeal to an invariance principle. -/
theorem sqrt_floor : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (f : Word → ℝ),
    (∀ xs, 0 ≤ f xs) → (∀ xs, total p xs ≤ f xs) →
    c * Real.sqrt n ≤ expect p n f := by
  let D := mean p (fun x => z p x ^ 4) + 3 * variance p ^ 2
  have hv := variance_pos p
  have h4 : 0 ≤ mean p (fun x => z p x ^ 4) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (mass_pos p x).le (by positivity)
  have hD : 0 < D := by unfold D; positivity
  let b := Real.sqrt ((D + 1) / variance p)
  have hb : 0 < b := by unfold b; positivity
  have hb2 : b ^ 2 * variance p = D + 1 := by
    unfold b; rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hv.ne']
  refine ⟨1 / (2 * b ^ 3), by positivity, fun n f hf ht => ?_⟩
  by_cases h : n = 0
  · simp only [h,Nat.cast_zero,Real.sqrt_zero,mul_zero,expect]; exact hf []
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  let s := Real.sqrt (n:ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = n := Real.sq_sqrt (by positivity)
  have hbound : expect p n (fun xs => total p xs ^ 4) ≤ (n:ℝ)^2 * D := by
    rw [total_fourth p hc]; unfold D
    nlinarith only [mul_nonneg (show 0 ≤ (n:ℝ)^2 - n by nlinarith) h4,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (variance p))]
  have hpoint (xs : Word) : (b*s)^2 * total p xs ^ 2 ≤
      (2 * (b*s)^3) * f xs + (-(b*s)^3) * total p xs + total p xs ^ 4 := by
    let x := total p xs
    have hx : |x| ≤ 2 * f xs - x := abs_le.mpr ⟨by linarith [hf xs],by dsimp [x]; linarith [ht xs]⟩
    have haux : (b*s)^2*x^2 ≤ (b*s)^3*|x| + x^4 := by
      rcases le_total |x| (b*s) with hle | hge
      · have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (b*s)^2*|x| by positivity)
        nlinarith only [hmul, show (b*s)^2 * |x| * |x| = (b*s)^2*x^2 by rw [mul_assoc, ← sq, sq_abs],
          show 0 ≤ x^4 by positivity]
      · have he := pow_le_pow_left₀ (by positivity) hge 2
        rw [sq_abs] at he
        nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg x),
          show 0 ≤ (b*s)^3 * |x| by positivity]
    change (b*s)^2*x^2 ≤ _ + _ * x + x^4
    nlinarith only [haux, mul_le_mul_of_nonneg_left hx (show 0 ≤ (b*s)^3 by positivity)]
  have he := expect_mono p n hpoint
  rw [expect_mul, expect_add, expect_add, expect_mul, expect_mul, total_mean p hc,
    total_square p hc, mul_zero, add_zero] at he
  have heq : (b*s)^2 * (n * variance p) = (n:ℝ)^2 * (D+1) := by
    rw [mul_pow, hs2, ← hb2]; ring
  rw [heq] at he
  apply le_of_mul_le_mul_left _ (show 0 < 2*(b*s)^3 by positivity)
  have ident : 2*(b*s)^3 * (1 / (2*b^3) * s) = (n:ℝ)^2 := by
    rw [← hs2]; field_simp
  rw [ident]; linarith only [he,hbound]

end
end CriticalMemory
