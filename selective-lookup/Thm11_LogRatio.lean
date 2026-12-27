module

public import Thm11_Moments

/-! Doubling the exponent cancels the main logarithms in the two-step
moment recursion. The residual Gaussian factor is 1 - 1/(4(n+1)^2),
so the errors telescope without any logarithmic loss. -/

@[expose] public section
namespace SelectiveLookup.FirstBit.Moments
open Finset Real
noncomputable section

theorem raw_pos (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (n : ℕ) : 0 < raw ι n := by
  apply sum_pos' (fun g _ => by positivity)
  refine ⟨0, mem_univ _, ?_⟩
  simp only [total, Pi.zero_apply, sgn_zero, sum_const, card_univ, nsmul_eq_mul, mul_one]
  positivity

private theorem log_small_loss {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1 / 2) :
    -2 * x ≤ log (1 - x) := by
  have h : 0 < 1 - x := by linarith
  apply le_trans _ (one_sub_inv_le_log_of_pos h)
  rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ h]
  nlinarith

/-- The second half-step is only used for odd exponents. -/
def jump (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) := log (raw ι (n + 2)) - log (raw ι n)

theorem jump_le (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (n : ℕ) (hn : Even n) :
    jump ι n ≤ log (n + 1 : ℝ) + log (Fintype.card ι) := by
  have h := log_le_log (raw_pos ι _) (recursion ι n hn).2
  rw [log_mul (by positivity) (raw_pos ι n).ne', log_mul (by positivity) (by positivity)] at h
  unfold jump
  linarith

theorem le_jump (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (n : ℕ) (hn : Even n)
    (hN : 2 * n ≤ Fintype.card ι) :
    log (n + 1 : ℝ) + log (Fintype.card ι) - 2 * (n : ℝ) / Fintype.card ι ≤ jump ι n := by
  let m : ℝ := Fintype.card ι
  have hm : 0 < m := by unfold m; positivity
  have hn' : 2 * (n : ℝ) ≤ m := by unfold m; exact_mod_cast hN
  have hsmall : (n : ℝ) / m ≤ 1 / 2 := (div_le_iff₀ hm).mpr (by linarith)
  have h := log_small_loss (by positivity) hsmall
  have hx : 0 < 1 - (n : ℝ) / m := by linarith
  have hmul : (m - n : ℝ) = m * (1 - n / m) := by field_simp
  have hh : (n + 1 : ℝ) * (m - n) * raw ι n ≤ raw ι (n + 2) := (recursion ι n hn).1
  rw [hmul] at hh
  have hr := raw_pos ι n
  have hlog := log_le_log (by positivity) hh
  rw [log_mul (by positivity) hr.ne', log_mul (by positivity) (by positivity),
    log_mul hm.ne' hx.ne'] at hlog
  change log (n + 1 : ℝ) + log m - 2 * n / m ≤ log (raw ι (n + 2)) - log (raw ι n)
  rw [mul_div_assoc]
  linarith

private theorem log_cancel (x : ℝ) (hx : 1 ≤ x) :
    -(1 / x - 1 / (x + 2)) ≤ log (2 * x - 1) + log (2 * x + 1) - 2 * log x - 2 * log 2 ∧
    log (2 * x - 1) + log (2 * x + 1) - 2 * log x - 2 * log 2 ≤ 0 := by
  have hx' : 0 < x := by linarith
  have ha : 0 < 2 * x - 1 := by linarith
  have eq : log (2 * x - 1) + log (2 * x + 1) - 2 * log x - 2 * log 2 =
      log (1 - 1 / (4 * x ^ 2)) := by
    rw [show 1 - 1 / (4 * x ^ 2) = (2 * x - 1) * (2 * x + 1) / (2 * x) ^ 2 by
      field_simp; ring, log_div (by positivity) (by positivity), log_mul ha.ne' (by positivity),
      log_pow, log_mul (by norm_num) hx'.ne']
    norm_num
    ring
  rw [eq]
  have h0 : 0 < 1 / (4 * x ^ 2) := by positivity
  have h1 : 1 / (4 * x ^ 2) ≤ (1 : ℝ) / 2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  constructor
  · refine le_trans ?_ (log_small_loss h0.le h1)
    field_simp
    nlinarith
  · exact Real.log_nonpos (by linarith) (by linarith)

/-- Twice the logarithm of the moment quotient after removal of `B log 2`. -/
def defect (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℕ) : ℝ :=
  log (raw ι (2 * B)) + log (raw ι 0) - 2 * log (raw ι B) - B * log 2

private theorem step_bound (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (n : ℕ) (hn : Even n) (hm : 4 * (n + 2) ≤ Fintype.card ι) :
    |defect ι (n + 2) - defect ι n| ≤
      (1 / ((n : ℝ) + 1) - 1 / (n + 2 + 1 : ℝ)) + (8 * n + 8 : ℝ) / Fintype.card ι := by
  have he : Even (2 * n) := ⟨n, two_mul _⟩
  have he' := he.add (by decide : Even 2)
  have hstep : defect ι (n + 2) - defect ι n = jump ι (2 * n) + jump ι (2 * n + 2) -
      2 * jump ι n - 2 * log 2 := by
    unfold defect jump
    rw [show 2 * (n + 2) = 2 * n + 2 + 2 by omega]
    push_cast
    ring
  have hcancel := log_cancel (n + 1 : ℝ) (by simp)
  rw [show (2 : ℝ) * (n + 1) - 1 = 2 * n + 1 by ring,
    show (2 : ℝ) * (n + 1) + 1 = 2 * n + 2 + 1 by ring,
    show (n : ℝ) + 1 + 2 = n + 2 + 1 by ring] at hcancel
  have h1 := le_jump ι (2 * n) he (by omega)
  have h2 := le_jump ι (2 * n + 2) he' (by omega)
  have h3 := le_jump ι n hn (by omega)
  have g1 := jump_le ι (2 * n) he
  have g2 := jump_le ι (2 * n + 2) he'
  have g3 := jump_le ι n hn
  push_cast at h1 h2 g1 g2
  have h4 : 0 ≤ 1 / ((n : ℝ) + 1) - 1 / (n + 2 + 1 : ℝ) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hh : 0 ≤ ((4 * n + 8 : ℝ) / Fintype.card ι) := by positivity
  have hh' : 0 ≤ (4 : ℝ) / Fintype.card ι := by positivity
  rw [hstep, abs_le]
  simp only [div_eq_mul_inv] at h1 h2 h3 hh hh' h4 hcancel ⊢
  constructor <;> linarith

theorem defect_even (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : ℕ) (he : Even B) (hm : 4 * B ≤ Fintype.card ι) :
    |defect ι B| ≤ 1 - 1 / (B + 1 : ℝ) + 2 * (B : ℝ) ^ 2 / Fintype.card ι := by
  obtain ⟨k,rfl⟩ := he
  induction k with
  | zero =>
    have h : defect ι (0 + 0) = 0 := by unfold defect; norm_num; ring
    rw [h]
    norm_num
  | succ k ih =>
    rw [show k + 1 + (k + 1) = k + k + 2 by omega] at hm ⊢
    have hs := step_bound ι (k + k) ⟨k,rfl⟩ hm
    have ht := abs_add_le (defect ι (k + k + 2) - defect ι (k + k)) (defect ι (k + k))
    rw [sub_add_cancel] at ht
    apply (ht.trans (add_le_add hs (ih (by omega)))).trans
    push_cast
    exact le_of_eq (by ring)

end
end SelectiveLookup.FirstBit.Moments
