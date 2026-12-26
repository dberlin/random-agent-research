module

public import FacetErosion
public import FieldMenu
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! Uniform finite and asymptotic bounds for the prescribed polynomial menu. -/
namespace LeakyCovers.ErosionRates
open FacetErosion Finset Real Filter
open scoped Classical Topology
noncomputable section

def alpha (η : ℝ) := η/2
def beta (η : ℝ) (h : ℕ) := alpha η / (2*(h+1))
def order (C : ℕ) (η : ℝ) := ⌈4*((C:ℝ)+2)/η⌉₊
def heads (N : ℕ) (η : ℝ) := ⌊(N:ℝ)^(1-alpha η)⌋₊
def width (N : ℕ) (η : ℝ) (h : ℕ) := ⌊(N:ℝ)^beta η h⌋₊
def binaryWidth (N : ℕ) := ⌈(logb 2 (N:ℝ))^2⌉₊

def headPrice (N q H h : ℕ) := 2*(q.choose (h+1):ℝ)*((H:ℝ)/N)^(h+1)

def price (N K q h : ℕ) (η : ℝ) :=
  menuPrice N K q (heads N η) h (headPrice N q (heads N η) h)

def factor (C : ℕ) (η : ℝ) := 2*sqrt (2*(C+1)/alpha η)

def constant (C h : ℕ) (η : ℝ) := 2+(h+1)*(9*factor C η + 1)

structure Valid (C h : ℕ) (η : ℝ) : Prop where
  pos : 0 < η
  small : η < 1/4
  degree : 1 ≤ h
  slack : (C:ℝ)+2 < (h+1)*alpha η/2

/-- An explicit threshold condition. It suffices for the exponential
term, including the polynomially many facets and short paths. -/
structure Ready (C N : ℕ) (η : ℝ) : Prop where
  two : 2 ≤ (N:ℝ)
  scale : 32*((C:ℝ)+1) ≤ (N:ℝ)^(1/2-alpha η)

variable {C h N q K : ℕ} {η : ℝ}

theorem choice_valid (C : ℕ) (pos : 0 < η) (small : η < 1/4) :
    Valid C (order C η) η := by
  refine ⟨pos,small,Nat.ceil_pos.mpr (by positivity),?_⟩
  have le : 4*((C:ℝ)+2)/η ≤ order C η := Nat.le_ceil _
  rw [div_le_iff₀ pos] at le
  unfold alpha; linarith

theorem beta_rat (r : ℚ) (h : ℕ) :
    beta r h = ((r / (4*(h+1)) : ℚ) : ℝ) := by
  unfold beta alpha; push_cast; field_simp; ring

theorem Valid.alpha_pos (v : Valid C h η) : 0 < alpha η := by
  unfold alpha; exact half_pos v.pos

theorem Valid.alpha_small (v : Valid C h η) : alpha η < 1/8 := by
  unfold alpha; linarith [v.small]

theorem Valid.beta_pos (v : Valid C h η) : 0 < beta η h := by
  have := v.alpha_pos
  unfold beta; positivity

theorem Valid.beta_small (v : Valid C h η) : 2*beta η h < 1 := by
  unfold beta
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith [v.alpha_small,Nat.cast_nonneg (α:=ℝ) h]

theorem Valid.eventually_ready (v : Valid C h η) : ∀ᶠ n : ℕ in atTop, Ready C n η := by
  have p : 0 < 1/2-alpha η := by linarith [v.alpha_small]
  have t := (tendsto_rpow_atTop p).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop 2),
      t.eventually (eventually_ge_atTop (32*((C:ℝ)+1)))] with n a b
  exact ⟨a,b⟩

theorem width_bounds (v : Valid C h η) (n : 1 ≤ (N:ℝ)) :
    1 ≤ width N η h ∧ (width N η h:ℝ) ≤ (N:ℝ)^beta η h ∧
      (N:ℝ)^beta η h / 2 ≤ width N η h := by
  have l : 1 ≤ (N:ℝ)^beta η h := Real.one_le_rpow n v.beta_pos.le
  have b : 1 ≤ width N η h := Nat.floor_pos.mpr l
  have d : (1:ℝ) ≤ width N η h := by exact_mod_cast b
  refine ⟨b,Nat.floor_le (by positivity),?_⟩
  have e : (N:ℝ)^beta η h < width N η h + 1 := Nat.lt_floor_add_one _
  linarith

theorem heads_bounds (v : Valid C h η) (n : 1 < (N:ℝ)) :
    0 < heads N η ∧ heads N η < N ∧
    (N:ℝ)^(1-alpha η)/2 ≤ heads N η ∧ (heads N η:ℝ) ≤ (N:ℝ)^(1-alpha η) := by
  have l : 1 ≤ (N:ℝ)^(1-alpha η) := Real.one_le_rpow n.le (by linarith [v.alpha_small])
  have b : 1 ≤ heads N η := Nat.floor_pos.mpr l
  have d : (1:ℝ) ≤ heads N η := by exact_mod_cast b
  have u : (heads N η:ℝ) ≤ (N:ℝ)^(1-alpha η) := Nat.floor_le (by positivity)
  have lt : (N:ℝ)^(1-alpha η) < N :=
    (Real.rpow_lt_rpow_of_exponent_lt n (show 1-alpha η < 1 by linarith [v.alpha_pos])).trans_eq
      (Real.rpow_one _)
  have e : (N:ℝ)^(1-alpha η) < heads N η + 1 := Nat.lt_floor_add_one _
  exact ⟨b,Nat.cast_lt.mp (u.trans_lt lt),by linarith,u⟩

private theorem log_le_power {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    log x ≤ x^r/r := by
  rw [le_div_iff₀ hr,mul_comm,← Real.log_rpow hx]
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)

/-- The rounding cost of the binary logarithmic width is included.
The threshold depends on the fixed degree through `beta`. -/
theorem binary_width_bound (v : Valid C h η) (n : 1 < (N:ℝ))
    (scale : (1 / (beta η h / 4) / log 2)^2 + 1 ≤ (N:ℝ)^(beta η h / 2)) :
    1 ≤ binaryWidth N ∧ (binaryWidth N:ℝ) ≤ (N:ℝ)^beta η h := by
  have b := v.beta_pos
  have l : 0 < log 2 := log_pos (by norm_num)
  have np : 0 < (N:ℝ) := by linarith
  have p : 0 < logb 2 (N:ℝ) := div_pos (log_pos n) l
  have log_le : logb 2 (N:ℝ) ≤ (1 / (beta η h / 4) / log 2)*(N:ℝ)^(beta η h/4) := by
    apply (div_le_div_of_nonneg_right (log_le_power np (by positivity : 0 < beta η h/4)) l.le).trans_eq
    ring
  have e : ((N:ℝ)^(beta η h/4))^2 = (N:ℝ)^(beta η h/2) := by
    rw [← Real.rpow_mul_natCast np.le]; push_cast; congr 1; ring
  have m : 1 ≤ (N:ℝ)^(beta η h/2) := Real.one_le_rpow n.le (by positivity)
  refine ⟨Nat.ceil_pos.mpr (by positivity),?_⟩
  calc
    _ ≤ (logb 2 (N:ℝ))^2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ ((1/(beta η h/4)/log 2)*(N:ℝ)^(beta η h/4))^2 + (N:ℝ)^(beta η h/2) :=
      add_le_add (pow_le_pow_left₀ p.le log_le _) m
    _ = ((1/(beta η h/4)/log 2)^2+1)*(N:ℝ)^(beta η h/2) := by rw [mul_pow,e]; ring
    _ ≤ (N:ℝ)^(beta η h/2)*(N:ℝ)^(beta η h/2) :=
      mul_le_mul_of_nonneg_right scale (by positivity)
    _ = _ := by rw [← Real.rpow_add np,add_halves]

theorem binary_eventually (v : Valid C h η) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ binaryWidth n ∧ (binaryWidth n:ℝ) ≤ (n:ℝ)^beta η h := by
  have t := (tendsto_rpow_atTop (half_pos v.beta_pos)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [v.eventually_ready,
    t.eventually (eventually_ge_atTop ((1 / (beta η h / 4) / log 2)^2 + 1))] with n r e
  exact binary_width_bound v (by linarith [r.two]) e

theorem collision_estimate (n : 1 ≤ (N:ℝ)) (cap : (q:ℝ) ≤ (N:ℝ)^beta η h) :
    2*(q.choose 2:ℝ)/N ≤ (N:ℝ)^(2*beta η h - 1) := by
  have np : 0 < (N:ℝ) := by linarith
  have l : 2*q.choose 2 ≤ q^2 := by
    rw [Nat.choose_two_right,sq]
    exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  rw [Real.rpow_sub_one np.ne',mul_comm (2:ℝ) (beta η h)]
  apply div_le_div_of_nonneg_right _ np.le
  have b : 2*(q.choose 2:ℝ) ≤ (q:ℝ)^2 := by exact_mod_cast l
  apply b.trans ((pow_le_pow_left₀ (by positivity) cap 2).trans_eq _)
  rw [← Real.rpow_mul_natCast np.le]; push_cast; rfl

theorem collision_budget (v : Valid C h η) (n : 1 ≤ (N:ℝ))
    (cap : (q:ℝ) ≤ (N:ℝ)^beta η h) : 2*q.choose 2 ≤ N := by
  have np : 0 < (N:ℝ) := by linarith
  have b := (collision_estimate n cap).trans
    (Real.rpow_le_one_of_one_le_of_nonpos n (by linarith [v.beta_small]))
  rw [div_le_one np] at b
  exact_mod_cast b

theorem collision_vanishes (v : Valid C h η) {Q : ℕ → ℕ}
    (cap : ∀ᶠ n : ℕ in atTop, (Q n:ℝ) ≤ (n:ℝ)^beta η h) :
    Tendsto (fun n => ((Q n).choose 2:ℝ)/n) atTop (𝓝 0) := by
  have p : 0 < 1 - 2*beta η h := by linarith [v.beta_small]
  have t := (tendsto_rpow_neg_atTop p).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
  · exact Eventually.of_forall fun n => by positivity
  filter_upwards [cap,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop 1)]
    with n b hn
  change _ ≤ (n:ℝ)^(-(1-2*beta η h))
  rw [neg_sub]
  exact (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) ((Q n).choose 2)])
    (Nat.cast_nonneg n)).trans (collision_estimate hn b)

theorem path_estimate (n : 1 ≤ (N:ℝ)) (ql : 1 ≤ q)
    (cap : (q:ℝ) ≤ (N:ℝ)^beta η h) :
    (q:ℝ)*pathCount q h ≤ (h+1)*(N:ℝ)^(alpha η/2) := by
  have p : 0 < (N:ℝ) := by linarith
  have le : pathCount q h ≤ (h+1)*q^h := by
    have t : pathCount q h ≤ ∑ _j ∈ range (h+1), q^h :=
      sum_le_sum fun j hj => (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_right ql
        (Nat.le_of_lt_succ (mem_range.mp hj)))
    simpa using t
  have e : beta η h*((h+1:ℕ):ℝ) = alpha η/2 := by
    unfold beta; push_cast; field_simp
  calc
    _ ≤ (q:ℝ)*((h+1)*(q:ℝ)^h) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by positivity)
    _ = (h+1:ℝ)*(q:ℝ)^(h+1) := by ring
    _ ≤ (h+1:ℝ)*((N:ℝ)^beta η h)^(h+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cap _) (by positivity)
    _ = _ := by rw [← Real.rpow_mul_natCast p.le,e]

theorem head_estimate (v : Valid C h η) (n : 1 < (N:ℝ))
    (cap : (q:ℝ) ≤ (N:ℝ)^beta η h) (k : K ≤ N^C) :
    K * headPrice N q (heads N η) h ≤ 2*(N:ℝ)^(-2:ℝ) := by
  have np : 0 < (N:ℝ) := by linarith
  have kb : (K:ℝ) ≤ (N:ℝ)^(C:ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast k
  have cb : (q.choose (h+1):ℝ) ≤ (N:ℝ)^(alpha η/2) := by
    have t : (q.choose (h+1):ℝ) ≤ (q:ℝ)^(h+1) := by exact_mod_cast Nat.choose_le_pow q (h+1)
    apply (t.trans (pow_le_pow_left₀ (by positivity) cap _)).trans_eq
    rw [← Real.rpow_mul_natCast np.le]
    congr 1; unfold beta; push_cast; field_simp
  have hb : (heads N η:ℝ)/N ≤ (N:ℝ)^(-alpha η) := by
    apply (div_le_div_of_nonneg_right (heads_bounds v n).2.2.2 np.le).trans_eq
    rw [← Real.rpow_sub_one np.ne']; congr 1; ring
  have l : (C:ℝ) + alpha η/2 + -alpha η*((h+1:ℕ):ℝ) ≤ -2 := by
    push_cast; nlinarith [v.slack,v.alpha_pos,Nat.cast_nonneg (α:=ℝ) h]
  calc
    _ = 2*((K:ℝ)*(q.choose (h+1):ℝ)*((heads N η:ℝ)/N)^(h+1)) := by unfold headPrice; ring
    _ ≤ 2*((N:ℝ)^(C:ℝ)*(N:ℝ)^(alpha η/2)*((N:ℝ)^(-alpha η))^(h+1)) := by
      gcongr
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast np.le,← Real.rpow_add np,← Real.rpow_add np]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n.le l) (by norm_num)

theorem surface_estimate (v : Valid C h η) (n : 2 ≤ (N:ℝ)) (kp : 1 ≤ K)
    (k : K ≤ N^C) :
    surfaceBound N K ≤ factor C η * (N:ℝ)^((1+alpha η)/2) := by
  have np : 0 < (N:ℝ) := by linarith
  have ap := v.alpha_pos
  have kb : (K:ℝ) ≤ (N:ℝ)^C := by exact_mod_cast k
  have z : log (2*K) ≤ (C+1:ℝ)*((N:ℝ)^alpha η/alpha η) := by
    have b : 2*(K:ℝ) ≤ (N:ℝ)^(C+1) := by
      rw [pow_succ,mul_comm]; exact mul_le_mul kb n (by norm_num) (by positivity)
    apply (Real.log_le_log (by positivity) b).trans
    rw [Real.log_pow,Nat.cast_succ]
    exact mul_le_mul_of_nonneg_left (log_le_power np ap) (by positivity)
  calc
    _ ≤ 2*sqrt (2*N*((C+1:ℝ)*((N:ℝ)^alpha η/alpha η))) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left z
        (by positivity))) (by norm_num)
    _ = _ := by
      have e : 2*N*((C+1:ℝ)*((N:ℝ)^alpha η/alpha η)) =
          2*(C+1:ℝ)/alpha η*(N:ℝ)^(1+alpha η) := by
        rw [Real.rpow_add np,Real.rpow_one]; ring
      rw [e,Real.sqrt_mul (by positivity),factor,← mul_assoc]
      rw [Real.sqrt_eq_rpow ((N:ℝ)^(1+alpha η)),← Real.rpow_mul np.le]; congr 2; ring

private theorem exp_estimate (v : Valid C h η) (n : 1 < (N:ℝ)) (k : K ≤ N^C)
    {d : ℝ} (dp : 0 ≤ d) (scale : 32*((C:ℝ)+d) ≤ (N:ℝ)^(1/2-alpha η)) :
    K * exp (-(heads N η:ℝ)/8) ≤ (N:ℝ)^(-d) := by
  have np : 0 < (N:ℝ) := by linarith
  have strong := mul_le_mul_of_nonneg_right scale (show 0 ≤ (N:ℝ)^(1/2:ℝ) by positivity)
  rw [← Real.rpow_add np,show 1/2-alpha η+1/2 = 1-alpha η by ring] at strong
  have b := mul_le_mul_of_nonneg_left (log_le_power np (by norm_num : 0 < (1/2:ℝ)))
    (show 0 ≤ (C:ℝ)+d by positivity)
  have u : exp (-(heads N η:ℝ)/8) ≤ (N:ℝ)^(-(C:ℝ)-d) := by
    rw [Real.rpow_def_of_pos np,Real.exp_le_exp]; linarith [(heads_bounds v n).2.2.1]
  have kb : (K:ℝ) ≤ (N:ℝ)^(C:ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast k
  apply (mul_le_mul kb u (exp_pos _).le (by positivity)).trans_eq
  rw [← Real.rpow_add np]; congr 1; ring

/-- The threshold `scale` pays for `(C+1) log N`, not just for `C log N`. -/
theorem tail_estimate (v : Valid C h η) (r : Ready C N η) (k : K ≤ N^C) :
    K * exp (-(heads N η:ℝ)/8) ≤ (N:ℝ)^(-1:ℝ) :=
  exp_estimate v (by linarith [r.two]) k (by norm_num) r.scale

private theorem unit_estimate (v : Valid C h η) (r : Ready C N η)
    (kp : 1 ≤ K) (k : K ≤ N^C) :
    surfaceBound N K/N + stepPrice N K (heads N η) ≤
      (9*factor C η + 1)*(N:ℝ)^(-1/2+3*alpha η/2) := by
  have n : 1 < (N:ℝ) := by linarith [r.two]
  have np : 0 < (N:ℝ) := by linarith
  have nn : 0 ≤ factor C η := by unfold factor; positivity
  let y := (N:ℝ)^(-1/2+3*alpha η/2)
  have b : surfaceBound N K / heads N η ≤ 2*factor C η*y := by
    have d : 0 < (N:ℝ)^(1-alpha η)/2 := by positivity
    apply (div_le_div_of_nonneg_left (by unfold surfaceBound; positivity : 0 ≤ surfaceBound N K)
      d (heads_bounds v n).2.2.1).trans
    apply (div_le_div_of_nonneg_right (surface_estimate v r.two kp k) d.le).trans_eq
    have eq : y = (N:ℝ)^((1+alpha η)/2)/(N:ℝ)^(1-alpha η) := by
      rw [← Real.rpow_sub np]; unfold y; congr 1; ring
    rw [eq]; ring
  have a : surfaceBound N K/N ≤ factor C η*y := by
    apply (div_le_div_of_nonneg_right (surface_estimate v r.two kp k) np.le).trans
    rw [mul_div_assoc,← Real.rpow_sub_one np.ne']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n.le
      (by linarith [v.alpha_pos])) nn
  have c : K*exp (-(heads N η:ℝ)/8) ≤ y :=
    (tail_estimate v r k).trans (Real.rpow_le_rpow_of_exponent_le n.le (by linarith [v.alpha_pos]))
  unfold stepPrice; rw [mul_div_assoc]
  change _ ≤ (9*factor C η+1)*y
  linarith

theorem price_bound (v : Valid C h η) (r : Ready C N η) (ql : 1 ≤ q)
    (cap : (q:ℝ) ≤ (N:ℝ)^beta η h) (kp : 1 ≤ K) (k : K ≤ N^C) :
    price N K q h η ≤ constant C h η * (N:ℝ)^(-1/2+η) := by
  have n : 1 < (N:ℝ) := by linarith [r.two]
  have np : 0 < (N:ℝ) := by linarith
  have top := (head_estimate v n cap k).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le n.le (by linarith [v.pos] : (-2:ℝ) ≤ -1/2+η))
    (by norm_num))
  have nn : 0 ≤ surfaceBound N K/N + stepPrice N K (heads N η) := by
    unfold stepPrice surfaceBound; positivity
  have main := mul_le_mul (path_estimate n.le ql cap) (unit_estimate v r kp k) nn (by positivity)
  calc
    _ = K*headPrice N q (heads N η) h + q*(pathCount q h:ℝ)*
        (surfaceBound N K/N + stepPrice N K (heads N η)) := by unfold price menuPrice; ring
    _ ≤ _ := add_le_add top main
    _ = _ := by
      have e : (N:ℝ)^(alpha η/2)*(N:ℝ)^(-1/2+3*alpha η/2) = (N:ℝ)^(-1/2+η) := by
        rw [← Real.rpow_add np]; congr 1; unfold alpha; ring
      rw [constant,← e]; ring

/-- One threshold for all admissible widths and caps, including both
rounding conventions. The constant is explicit in `h`, not just `η`. -/
theorem eventually_uniform (v : Valid C h η) :
    ∀ᶠ N : ℕ in atTop,
      0 < heads N η ∧ heads N η < N ∧ 1 ≤ binaryWidth N ∧ binaryWidth N ≤ width N η h ∧
      ∀ q : ℕ, 1 ≤ q → q ≤ width N η h → 2*q.choose 2 ≤ N ∧
        ∀ K : ℕ, 1 ≤ K → K ≤ N^C →
          price N K q h η ≤ constant C h η * (N:ℝ)^(-1/2+η) := by
  filter_upwards [v.eventually_ready,binary_eventually v] with N r b
  have n : 1 < (N:ℝ) := by linarith [r.two]
  have t := heads_bounds v n
  refine ⟨t.1,t.2.1,b.1,Nat.le_floor b.2,fun q ql qu => ?_⟩
  have cap := (Nat.cast_le.mpr qu).trans (width_bounds v n.le).2.1
  exact ⟨collision_budget v n.le cap,fun _ kp k => price_bound v r ql cap kp k⟩

theorem price_nonneg (N K q h : ℕ) (η : ℝ) : 0 ≤ price N K q h η := by
  unfold price menuPrice headPrice stepPrice surfaceBound; positivity

theorem price_bigO (v : Valid C h η) {Q K : ℕ → ℕ}
    (qok : ∀ᶠ n : ℕ in atTop, 1 ≤ Q n ∧ Q n ≤ width n η h)
    (kok : ∀ᶠ n : ℕ in atTop, 1 ≤ K n ∧ K n ≤ n^C) :
    (fun n => price n (K n) (Q n) h η) =O[atTop] (fun n => (n:ℝ)^(-1/2+η)) := by
  apply Asymptotics.IsBigO.of_bound (constant C h η)
  filter_upwards [eventually_uniform v,qok,kok] with n z q k
  rw [Real.norm_of_nonneg (price_nonneg ..),Real.norm_of_nonneg (by positivity)]
  exact (z.2.2.2.2 _ q.1 q.2).2 _ k.1 k.2

theorem width_bigO (v : Valid C h η) :
    (fun n => price n (n^C) (width n η h) h η) =O[atTop] (fun n => (n:ℝ)^(-1/2+η)) := by
  apply price_bigO v
  · filter_upwards [eventually_uniform v] with n z
    exact ⟨z.2.2.1.trans z.2.2.2.1,le_rfl⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact ⟨one_le_pow₀ hn,le_rfl⟩

theorem binary_bigO (v : Valid C h η) :
    (fun n => price n (n^C) (binaryWidth n) h η) =O[atTop] (fun n => (n:ℝ)^(-1/2+η)) := by
  apply price_bigO v
  · filter_upwards [eventually_uniform v] with n z
    exact ⟨z.2.2.1,z.2.2.2.1⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact ⟨one_le_pow₀ hn,le_rfl⟩

/-- Quantifiers with a rational input slack and a rational positive
exponent. The degree and the implied constant precede the size and width. -/
theorem rational_rates (C : ℕ) (r : ℚ) (p : 0 < r) (u : r < 1/4) :
    ∃ h : ℕ, ∃ b : ℚ, 1 ≤ h ∧ 0 < b ∧ (b:ℝ) = beta r h ∧
      ∀ᶠ n : ℕ in atTop, 1 ≤ binaryWidth n ∧ (binaryWidth n:ℝ) ≤ (n:ℝ)^(b:ℝ) ∧
        ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ (n:ℝ)^(b:ℝ) → 2*q.choose 2 ≤ n ∧
          ∀ K : ℕ, 1 ≤ K → K ≤ n^C →
            price n K q h r ≤ constant C h r * (n:ℝ)^(-1/2+(r:ℝ)) := by
  let h := order C r
  let b := r / (4*(h+1))
  have upper : (r:ℝ)*4 < 1 := by exact_mod_cast (lt_div_iff₀ (by norm_num : (0:ℚ) < 4)).mp u
  have v : Valid C h r := choice_valid C (by exact_mod_cast p) (by linarith)
  have e : (b:ℝ) = beta r h := (beta_rat r h).symm
  refine ⟨h,b,v.degree,by unfold b; positivity,e,?_⟩
  rw [e]
  filter_upwards [eventually_uniform v,binary_eventually v] with n qok bOK
  exact ⟨bOK.1,bOK.2,fun _ l cap => qok.2.2.2.2 _ l (Nat.le_floor cap)⟩

/-- The exponential exception, including the short paths and the
facet cap, can in fact be made smaller than any fixed inverse power. -/
theorem tail_any_power (v : Valid C h η) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ q K : ℕ, 1 ≤ q → (q:ℝ) ≤ (n:ℝ)^beta η h → K ≤ n^C →
      q*(pathCount q h:ℝ)*(K*exp (-(heads n η:ℝ)/8)) ≤ (h+1)*(n:ℝ)^(-(d:ℝ)) := by
  have p : 0 < 1/2-alpha η := by linarith [v.alpha_small]
  have t := (tendsto_rpow_atTop p).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [v.eventually_ready,t.eventually (eventually_ge_atTop
    (32*((C:ℝ)+d+1)))] with n r scale
  intro q K ql cap k
  have n1 : 1 < (n:ℝ) := by linarith [r.two]
  have np : 0 < (n:ℝ) := by linarith
  change 32*((C:ℝ)+d+1) ≤ (n:ℝ)^(1/2-alpha η) at scale
  rw [add_assoc] at scale
  apply (mul_le_mul (path_estimate n1.le ql cap)
    (exp_estimate v n1 k (by positivity) scale) (by positivity) (by positivity)).trans
  rw [mul_assoc,← Real.rpow_add np]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n1.le
    (by linarith [v.alpha_small])) (by positivity)

/-- `prob` uses a classical decision procedure internally; the evaluated
menu counts use the field's and naturals' decision procedures. -/
theorem prob_filter {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] :
    prob P = ((univ.filter P).card : ℝ) / Fintype.card A := by
  unfold prob; congr 3; ext c; simp

section Field
variable {I : Type*} [Field I] [Fintype I] [DecidableEq I]

/-- Actual, uniformly averaged loss on the surviving coefficient lists.
The ordered nodes are arbitrary and need not see any of the facets. -/
theorem field_price (v : Valid C h η) (r : Ready C (Fintype.card I) η)
    (nodes : Fin q ↪ I) (ql : 1 ≤ q) (cap : (q:ℝ) ≤ (Fintype.card I:ℝ)^beta η h)
    (kp : 1 ≤ K) (k : K ≤ Fintype.card I ^ C) {F : Type*}
    (a : F → Facet I) (s : Finset F) (size : s.card ≤ K) :
    avg (fun c : FieldMenu.Kept nodes h => erosion (hit a s) (FieldMenu.cut nodes c)) ≤
      constant C h η * (Fintype.card I:ℝ)^(-1/2+η) := by
  have n : 1 < (Fintype.card I:ℝ) := by linarith [r.two]
  have room := collision_budget v n.le cap
  obtain ⟨ne,_,sz,marg,head⟩ := FieldMenu.field_menu nodes v.degree room
  let H := heads (Fintype.card I) η
  have menu : Menu (fun c : FieldMenu.Kept nodes h => FieldMenu.cut nodes c)
      q H h (headPrice (Fintype.card I) q H h) := by
    refine ⟨sz,fun i => ?_,fun A e => ?_⟩
    · rw [prob_filter]; exact marg i
    · rw [prob_filter]; exact head H A e
  have z := heads_bounds v n
  exact (menu_erosion menu (by unfold headPrice; positivity) z.1 z.2.1.le kp a s size).trans
    (price_bound v r ql cap kp k)

/-- The witness nodes precede every choice of facet family, including
its size. Distinct coefficient lists may yield identical cuts. -/
theorem common_field_menu (v : Valid C h η) (r : Ready C (Fintype.card I) η)
    (ql : 1 ≤ q) (cap : (q:ℝ) ≤ (Fintype.card I:ℝ)^beta η h) :
    ∃ nodes : Fin q ↪ I, Nonempty (FieldMenu.Kept nodes h) ∧
      Fintype.card (FieldMenu.Kept nodes h) ≤ Fintype.card I ^ (h+1) ∧
      (∀ c : FieldMenu.Kept nodes h, (FieldMenu.cut nodes c).card = q) ∧
      ∀ (F : Type*) (a : F → Facet I) (s : Finset F), s.card ≤ Fintype.card I ^ C →
        avg (fun c : FieldMenu.Kept nodes h => erosion (hit a s) (FieldMenu.cut nodes c)) ≤
          constant C h η * (Fintype.card I:ℝ)^(-1/2+η) := by
  have room := collision_budget v (by linarith [r.two] : 1 ≤ (Fintype.card I:ℝ)) cap
  obtain ⟨nodes⟩ := FieldMenu.nodes_exist (I:=I) room
  obtain ⟨ne,count,sz,_⟩ := FieldMenu.field_menu nodes v.degree room
  exact ⟨nodes,ne,count,sz,fun _ a s size =>
    field_price v r nodes ql cap (one_le_pow₀ Fintype.card_pos) le_rfl a s size⟩

end Field

#check common_field_menu
#print axioms common_field_menu
#check field_price
#print axioms field_price
#check tail_any_power
#print axioms tail_any_power
#check choice_valid
#print axioms choice_valid
#check heads_bounds
#print axioms heads_bounds
#check width_bounds
#print axioms width_bounds
#check rational_rates
#print axioms rational_rates
#check eventually_uniform
#print axioms eventually_uniform
#check price_bigO
#print axioms price_bigO
#check binary_bigO
#print axioms binary_bigO
#check width_bigO
#print axioms width_bigO
#check head_estimate
#check surface_estimate
#check tail_estimate
#check price_bound
#print axioms price_bound
#check path_estimate
#check binary_eventually
#print axioms binary_eventually
#check collision_vanishes
#print axioms collision_vanishes
#check collision_budget
#print axioms collision_budget
end
end LeakyCovers.ErosionRates
