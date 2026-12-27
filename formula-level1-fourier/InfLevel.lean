module

public import InfRead

/-! Heavy/light splitting. Choosing the smaller read threshold
`⌊log log (M+16) / 20⌋` permits elementary uniform estimates. -/

@[expose] public section
namespace LevelOne.Inf
noncomputable section
open Finset Real
variable {n r : ℕ} {M : ℝ}

theorem reads_sum (f : Formula n) : ∑ i, f.reads i = f.leaves := by
  induction f <;> simp [Formula.reads, Formula.leaves, sum_add_distrib, *]

theorem split {C : ℝ} (hc : 0 < C) (H : VarianceBound C) (f : Formula n) (hr : 1 ≤ r) :
    level f.eval ≤ sqrt (f.leaves / (r : ℝ)) + 100*C*r*(f.leaves : ℝ) ^ exponent r := by
  let W := univ.filter fun i => r < f.reads i
  have h : W.card * r ≤ f.leaves := by
    rw [← reads_sum]
    calc
      _ = ∑ _i ∈ W, r := by simp
      _ ≤ ∑ i ∈ W, f.reads i := sum_le_sum fun i hi => le_of_lt (mem_filter.mp hi).2
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  unfold level
  rw [← sum_add_sum_compl W]
  refine add_le_add ((heavy _ W).trans (sqrt_le_sqrt ?_))
    ((sum_le_sum fun i _ => coeff_le f.eval i).trans (light_bound hc H f hr _ ?_))
  · apply (le_div_iff₀ (by positivity)).2; exact_mod_cast h
  · intro i hi; simpa [W] using hi

def slow (M : ℝ) := log (log (M+16))

theorem slow_pos (hM : 1 ≤ M) : 0 < slow M := by
  have h : exp 1 < M+16 := by linarith [exp_one_lt_d9]
  exact log_pos ((lt_log_iff_exp_lt (by linarith : 0 < M+16)).mpr h)

theorem phi_eq (hM : 1 ≤ M) : phi M = sqrt M / sqrt (slow M) := by
  exact sqrt_div (by linarith) _

private theorem decay (hm : 1 ≤ M) (hr : 1 ≤ r) (h : 20 * r ≤ slow M) :
    16 * (r : ℝ)^2 ≤ M ^ delta r := by
  have hp : 0 < M := by linarith
  have rh : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h1 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have el : exp (20 * (r : ℝ)) ≤ log (M+16) := by
    apply (le_log_iff_exp_le (log_pos (by linarith : 1 < M+16))).mp h
  have upper : log (M+16) ≤ log M + 16 := by
    have e : M+16 ≤ M*17 := by linarith
    refine (log_le_log (by linarith) e).trans ?_
    rw [log_mul hp.ne' (by norm_num : (17:ℝ) ≠ 0)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 17)]
  have pw : (4:ℝ)^r ≤ exp (3*r) := by
    rw [← exp_log (by positivity : (0:ℝ) < 4^r), log_pow]
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) r)]
  have quad : 64*(r:ℝ)^2 ≤ exp (17*r) := by
    have e : 8*(r:ℝ) ≤ exp (8*r) := by linarith [add_one_le_exp (8*(r:ℝ))]
    calc
      _ = (8*(r:ℝ)) * (8*r) := by ring
      _ ≤ exp (8*r) * exp (8*r) := by gcongr
      _ ≤ _ := by rw [← exp_add]; apply exp_le_exp.mpr; linarith
  have low : 64*(r:ℝ)^2 * 4^r ≤ log M + 16 := by
    refine (mul_le_mul quad pw (by positivity) (by positivity)).trans ?_
    rw [← exp_add, show 17*(r:ℝ)+3*r = 20*r by ring]
    exact el.trans upper
  have four : 4 ≤ (4:ℝ)^r := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hr
  rw [rpow_def_of_pos hp]
  refine le_trans ?_ (add_one_le_exp _)
  unfold delta
  rw [← div_eq_mul_one_div]
  suffices 16*(r:ℝ)^2 ≤ log M / (2*(4^r-1)) by linarith
  apply (le_div_iff₀ (by linarith)).2
  have sq : 1 ≤ (r:ℝ)^2 := by nlinarith
  linarith [mul_nonneg (sq_nonneg (r:ℝ)) (show 0 ≤ (4:ℝ)^r by positivity)]

private theorem balance (hm : 1 ≤ M) (hr : 1 ≤ r) (lo : 20 * r ≤ slow M) (hi : slow M ≤ 40*r) :
    sqrt (M / (r : ℝ)) ≤ 7 * phi M ∧ r * M ^ exponent r ≤ phi M := by
  have hp : 0 < M := by linarith
  have lp := slow_pos hm
  have rh : (1:ℝ) ≤ r := by exact_mod_cast hr
  rw [phi_eq hm, sqrt_div hp.le]
  have e : sqrt (slow M) ≤ 7 * sqrt r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt lp.le, sq_sqrt (by positivity : (0:ℝ) ≤ r)]; linarith
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left e (sqrt_nonneg M)]
  · have sr : sqrt (slow M) ≤ 16 * r := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_sqrt lp.le]; nlinarith
    have er : (r:ℝ) * sqrt (slow M) ≤ M ^ delta r := by
      refine le_trans ?_ (decay hm hr lo)
      linarith [mul_le_mul_of_nonneg_left sr (Nat.cast_nonneg (α := ℝ) r)]
    rw [exponent, rpow_sub hp, ← sqrt_eq_rpow, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left er (sqrt_nonneg M)]

/-- Theorem 2. -/
theorem level_bound (tal : TalTail) : ∃ C : ℝ, 0 < C ∧ LevelBound C := by
  obtain ⟨C,hc,H⟩ := variance_dual tal
  refine ⟨7 + 100*C, by positivity, ?_⟩
  intro n f
  let M := (f.leaves : ℝ)
  have hm : 1 ≤ M := by unfold M; exact_mod_cast leaves_pos f
  have lp := slow_pos hm
  have np : 0 ≤ phi M := sqrt_nonneg _
  rcases le_total (slow M) 20 with small | large
  · have h : sqrt M ≤ 5 * phi M := by
      rw [phi_eq hm, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      have e : sqrt (slow M) ≤ 5 := by
        apply le_of_sq_le_sq _ (by norm_num)
        rw [sq_sqrt lp.le]; linarith
      linarith [mul_le_mul_of_nonneg_left e (sqrt_nonneg M)]
    refine (level_le _).trans ((sqrt_bound hc H f).trans ?_)
    change 2*C*sqrt M ≤ (7+100*C)*phi M
    linarith [mul_le_mul_of_nonneg_left h hc.le, mul_nonneg hc.le np]
  · let r := ⌊slow M / 20⌋₊
    have hr : 1 ≤ r := Nat.le_floor (by push_cast; linarith)
    have lo : 20 * r ≤ slow M := by
      unfold r; linarith [Nat.floor_le (by positivity : 0 ≤ slow M / 20)]
    have hi : slow M ≤ 40 * r := by
      have e : (1:ℝ) ≤ r := by exact_mod_cast hr
      have h : slow M / 20 < (r:ℝ)+1 := Nat.lt_floor_add_one _
      linarith
    obtain ⟨heavyBound, lightBound⟩ := balance hm hr lo hi
    refine (split hc H f hr).trans ?_
    change sqrt (M / (r : ℝ)) + 100*C*r*M ^ exponent r ≤ (7+100*C)*phi M
    linarith only [heavyBound, mul_le_mul_of_nonneg_left lightBound (show 0 ≤ 100*C by positivity)]

#check read_influence
#print axioms read_influence
#check level_bound
#print axioms level_bound

end
end LevelOne.Inf
