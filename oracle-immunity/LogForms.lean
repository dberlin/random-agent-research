module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Small positive linear forms in log 2. Pairing x^j with (2/x)^j
keeps the only denominators in the integrated Laurent expansion ≤ n. -/
@[expose] public section
noncomputable section
namespace Oracle.PH.Forms
open intervalIntegral Real Filter Topology
open MeasureTheory (volume ae_restrict_of_forall_mem)

def kernel (x : ℝ) := 3-x-2/x

def term (n j : ℕ) (x : ℝ) := kernel x ^ n * (x^j+(2/x)^j) / x

def I (n j : ℕ) := ∫ x in (1:ℝ)..2, term n j x

theorem integrable (n j : ℕ) {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    IntervalIntegrable (term n j) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hb]
  have h : ∀ x ∈ Set.Icc a b, x ≠ 0 := fun _ hx => (ha.trans_le hx.1).ne'
  unfold term kernel
  fun_prop (disch := exact h)

theorem I_zero : I 0 0 = 2*log 2 := by
  unfold I
  simp only [term,pow_zero,one_mul,div_eq_mul_inv,integral_const_mul]
  rw [integral_inv_of_pos (by norm_num) (by norm_num)]
  norm_num

theorem I_base (j : ℕ) : I 0 (j+1) = 2*(2^(j+1)-1)/(j+1:ℝ) := by
  have h0 : (0:ℝ) ∉ Set.uIcc 1 2 := by norm_num [Set.uIcc_of_le]
  have eq : I 0 (j+1) = ∫ x in (1:ℝ)..2, x^j + 2^(j+1)*x^(-((j:ℤ)+2)) := by
    apply integral_congr
    intro x hx
    have hx0 : x ≠ 0 := by intro he; exact h0 (he ▸ hx)
    simp only [term,pow_zero,one_mul,zpow_neg,show (j:ℤ)+2 = ((j+2:ℕ):ℤ) by omega,
      zpow_natCast,div_pow,pow_succ]
    field_simp
  rw [eq, integral_add (intervalIntegrable_pow _) ((intervalIntegrable_zpow (Or.inr h0)).const_mul _),
      integral_pow, integral_const_mul,integral_zpow (Or.inr ⟨by omega,h0⟩)]
  rw [show -((j:ℤ)+2)+1 = -((j+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,one_zpow]
  push_cast
  have hp : (j:ℝ)+1 ≠ 0 := by positivity
  rw [show -((j:ℝ)+2)+1 = -((j:ℝ)+1) by ring]
  field_simp
  ring

def prev (j : ℕ) := if j = 0 then 1 else j-1
def weight (j : ℕ) : ℤ := if j = 0 then 1 else 2

theorem recurrence (n j : ℕ) :
    I (n+1) j = 3*I n j - I n (j+1) - (weight j:ℝ)*I n (prev j) := by
  have hi (k : ℕ) := integrable n k (show (0:ℝ) < 1 by norm_num) (show (1:ℝ) ≤ 2 by norm_num)
  unfold I
  rw [← integral_const_mul,← integral_sub ((hi _).const_mul _) (hi _),← integral_const_mul,
      ← integral_sub (((hi _).const_mul _).sub (hi _)) ((hi _).const_mul _)]
  apply integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
  have hx0 : x ≠ 0 := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hx.1).ne'
  cases j <;> simp [term,kernel,pow_succ,prev,weight] <;> field_simp <;> ring

def Form (N n : ℕ) (x : ℝ) := ∃ a b : ℤ,
  (N.lcmUpto : ℝ)*x = (a:ℝ)*log 2 + b ∧ |a| ≤ 2*6^n*(N.lcmUpto:ℤ)

theorem linear (N n j : ℕ) (h : n+j ≤ N) : Form N n (I n j) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero =>
      refine ⟨2*N.lcmUpto,0,?_,?_⟩
      · rw [I_zero]; push_cast; ring
      · rw [abs_of_nonneg (by positivity)]; simp
    | succ j =>
      have hd : j+1 ∣ N.lcmUpto := Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      obtain ⟨d,hd⟩ := hd
      refine ⟨0,2*(2^(j+1)-1)*(d:ℤ),?_,by simp⟩
      rw [I_base,hd]
      push_cast
      field_simp
      ring
  | succ n ih =>
    obtain ⟨a,b,he,ha⟩ := ih j (by omega)
    obtain ⟨c,d,hf,hc⟩ := ih (j+1) (by omega)
    obtain ⟨e,f,hg,hh⟩ := ih (prev j) (by unfold prev; split <;> omega)
    refine ⟨3*a-c-weight j*e,3*b-d-weight j*f,?_,?_⟩
    · rw [recurrence]; push_cast; linear_combination 3*he - hf - (weight j:ℝ)*hg
    · have hw : |weight j| ≤ 2 := by unfold weight; split <;> norm_num
      have h₁ := abs_sub (3*a-c) (weight j*e)
      have h₂ := abs_sub (3*a) c
      rw [abs_mul] at h₁ h₂
      rw [pow_succ]
      norm_num at h₂
      nlinarith [mul_le_mul_of_nonneg_right hw (abs_nonneg e)]

theorem kernel_bounds (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) 2) : 0 ≤ kernel x ∧ kernel x ≤ 1/5 := by
  have h : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  unfold kernel
  constructor <;> field_simp <;> nlinarith [hx.1,hx.2,sq_nonneg (x-7/5)]

theorem upper (n : ℕ) : I n 0 ≤ 2*(1/5)^n := by
  have h (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) 2) : term n 0 x ≤ 2*(1/5)^n := by
    obtain ⟨h₀,h₁⟩ := kernel_bounds x hx
    simp only [term,pow_zero]
    rw [div_le_iff₀ (show 0 < x from lt_of_lt_of_le (by norm_num) hx.1)]
    nlinarith [pow_le_pow_left₀ h₀ h₁ n,mul_le_mul_of_nonneg_left hx.1
      (show 0 ≤ (1/5:ℝ)^n by positivity)]
  have hu := integral_mono_on (by norm_num : (1:ℝ) ≤ 2)
    (integrable n 0 (by norm_num) (by norm_num)) intervalIntegrable_const h
  rw [integral_const,smul_eq_mul,show (2:ℝ)-1 = 1 by norm_num,one_mul] at hu
  exact hu

theorem lower (n : ℕ) : (1/6)^(n+1) ≤ I n 0 := by
  have ho (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) 2) : 0 ≤ term n 0 x := by
    have h := (kernel_bounds x hx).1
    have h' : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    unfold term; positivity
  have h (x : ℝ) (hx : x ∈ Set.Icc (4/3:ℝ) (3/2)) : (1/6)^n ≤ term n 0 x := by
    have hp : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    have hk : 1/6 ≤ kernel x := by unfold kernel; field_simp; nlinarith [hx.1,hx.2]
    simp only [term,pow_zero]
    rw [le_div_iff₀ hp]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hk n) (by linarith [hx.2])
      hp.le (le_trans (by positivity) (pow_le_pow_left₀ (by norm_num) hk n))
  have hlo := integral_mono_on (by norm_num : (4/3:ℝ) ≤ 3/2) intervalIntegrable_const
    (integrable n 0 (by norm_num) (by norm_num)) h
  have hhi := integral_mono_interval (by norm_num : (1:ℝ) ≤ 4/3) (by norm_num : (4/3:ℝ) ≤ 3/2)
    (by norm_num : (3/2:ℝ) ≤ 2) (ae_restrict_of_forall_mem measurableSet_Ioc
      (fun x hx => ho x (Set.Ioc_subset_Icc_self hx))) (integrable n 0 (by norm_num) (by norm_num))
  rw [integral_const,smul_eq_mul] at hlo
  unfold I; rw [pow_succ]; linarith

theorem lcm_bound : ∀ᶠ n : ℕ in atTop, (n.lcmUpto:ℝ) ≤ (9/2:ℝ)^n := by
  have hδ : 0 < (log (9/2) - log 4)/2 := by
    have := log_lt_log (by norm_num : (0:ℝ) < 4) (by norm_num : (4:ℝ) < 9/2)
    linarith
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound hδ
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 1] with n hn hn'
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn'
  change ‖log (n:ℝ)‖ ≤ _ * ‖(n:ℝ) ^ (1/2:ℝ)‖ at hn
  rw [← sqrt_eq_rpow,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] at hn
  have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) (sqrt_nonneg (n:ℝ))
  have h₂ := Chebyshev.psi_le hp
  rw [Chebyshev.psi_eq_log_lcmUpto] at h₂
  have hl : 0 < (n.lcmUpto:ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  rw [← log_le_log_iff hl (by positivity),log_pow]
  nlinarith only [h₁,h₂,congrArg (fun x : ℝ => x*((log (9/2)-log 4)/2)) (sq_sqrt (by positivity : (0:ℝ) ≤ n))]

#print axioms linear
#print axioms lcm_bound
end Oracle.PH.Forms
end
