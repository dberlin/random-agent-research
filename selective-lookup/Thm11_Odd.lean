module

public import Thm11_LogRatio

/-! An odd exponent costs only an absolute additive constant in the logarithm.
The two adjacent log-convexity inequalities are used before taking any
asymptotic estimates, including at B = 1. -/

@[expose] public section
namespace SelectiveLookup.FirstBit.Moments
open Finset Real
noncomputable section

private theorem convex (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (n : ℕ) :
    2 * log (raw ι (n + 1)) ≤ log (raw ι n) + log (raw ι (n + 2)) := by
  let v (j : ℕ) (g : Vec ι) := √|total g| ^ j
  have hv (j : ℕ) (g : Vec ι) : v j g ^ 2 = |total g| ^ j := by
    unfold v
    rw [← pow_mul, Nat.mul_comm, pow_mul, sq_sqrt (abs_nonneg _)]
  have hp (g : Vec ι) : v n g * v (n + 2) g = |total g| ^ (n + 1) := by
    rw [← hv]
    unfold v
    rw [← pow_add, ← pow_mul, show n + (n + 2) = (n + 1) * 2 by omega]
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (v n) (v (n + 2))
  simp only [hp, hv] at h
  have a := raw_pos ι n
  have b := raw_pos ι (n + 1)
  have c := raw_pos ι (n + 2)
  have hl := log_le_log (show 0 < raw ι (n + 1) ^ 2 by positivity)
    (show raw ι (n + 1) ^ 2 ≤ raw ι n * raw ι (n + 2) from h)
  rw [log_pow, log_mul a.ne' c.ne'] at hl
  norm_num at hl
  exact hl

private theorem coarse (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (n : ℕ) (he : Even n) (hm : 2 * n ≤ Fintype.card ι) :
    log (n + 1 : ℝ) + log (Fintype.card ι) - 1 ≤ jump ι n := by
  have hb : 2 * (n : ℝ) / Fintype.card ι ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hm
  exact (sub_le_sub_left hb _).trans (le_jump ι n he hm)

private theorem odd_step (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (n : ℕ) (he : Even n) (hm : 4 * (n + 1) ≤ Fintype.card ι) :
    |defect ι (n + 1) - defect ι n| ≤ 6 := by
  have hh : Even (2 * n) := ⟨n, two_mul _⟩
  have h₁ := jump_le ι n he
  have h₂ := coarse ι n he (by omega)
  have h₃ := jump_le ι (n + 2) (he.add (by decide : Even 2))
  have h₄ := jump_le ι (2 * n) hh
  have h₅ := coarse ι (2 * n) hh (by omega)
  have hc := convex ι n
  have hd := convex ι (n + 1)
  have hf := convex ι (n + 2)
  have hlow : log (n + 1 : ℝ) ≤ log (2 * n + 1 : ℝ) :=
    log_le_log (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  have hhigh : log (2 * n + 1 : ℝ) ≤ log 2 + log (n + 1 : ℝ) := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by linarith)
  have hend : log (n + 2 + 1 : ℝ) ≤ log 3 + log (n + 1 : ℝ) := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  have h6 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h7 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  unfold jump at h₁ h₂ h₃ h₄ h₅
  unfold defect
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, abs_le]
  push_cast at h₃ h₄ h₅ ⊢
  constructor <;> linarith

theorem defect_bound (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : ℕ) (hm : 4 * B ≤ Fintype.card ι) :
    |defect ι B| ≤ 7 + 2 * (B : ℝ) ^ 2 / Fintype.card ι := by
  rcases Nat.even_or_odd B with h | ⟨k,rfl⟩
  · apply (defect_even ι B h hm).trans
    linarith [show 0 ≤ 1 / (B + 1 : ℝ) by positivity]
  · have he : Even (2 * k) := ⟨k, two_mul _⟩
    have hl := defect_even ι (2 * k) he (by omega)
    have hu := odd_step ι (2 * k) he hm
    have ht := abs_add_le (defect ι (2 * k + 1) - defect ι (2 * k)) (defect ι (2 * k))
    rw [sub_add_cancel] at ht
    apply (ht.trans (add_le_add hu hl)).trans
    have hq : 2 * ((2 * k : ℕ) : ℝ) ^ 2 / Fintype.card ι ≤
        2 * ((2 * k + 1 : ℕ) : ℝ) ^ 2 / Fintype.card ι := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast
      nlinarith [(Nat.cast_nonneg (α := ℝ) k)]
    linarith [show 0 ≤ 1 / (((2 * k : ℕ) : ℝ) + 1) by positivity]

end
end SelectiveLookup.FirstBit.Moments
