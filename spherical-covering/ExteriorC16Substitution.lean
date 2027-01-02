module

public import ExteriorC16Poly
public import ExteriorC16Coefficients
public import ExteriorC16Finite
public import ExteriorBase

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Substitution
open Real Finset Diagonal C14 Slope AxisPolynomial
open Poly (lit)

/-! Homogeneous substitution for the signed residuals. At order `m` clear
just the first `m` factors of the common product. Adjacent factors cancel
in the two-step recurrence. This keeps the degree linear in the order. -/

abbrev Corner := Bool × Bool × Bool

def root (b : Bool) : ℚ :=
  if b then 125331413731550025122/10^20 else 125331413731550025119/10^20

def err (b : Bool) : ℚ := if b then 1/10^24 else -(1/10^24)

def horner : List ℤ → Poly
  | [] => 0
  | a::p => lit a + Poly.t * horner p

def baseP (p : List ℤ) (a b : Bool) :=
  lit (root a) * (1 + Poly.t * horner p * lit (1/(den:ℚ))) + lit (err b)

def f (k : ℕ) := 1 + lit ((k:ℚ)-1) * Poly.t

def block (a : ℕ) : ℕ → Poly
  | 0 => 1
  | k+1 => block a k * f (a+k)

def seedP (c : Corner) : ℕ → Poly
  | 0 => baseP coeff₀ c.1 c.2.1
  | 1 => f 0 * baseP coeff₁ c.1 c.2.2
  | d+2 => f d ^ 2 * seedP c d

def initialP (c : Corner) (d : ℕ) : ℕ → Poly
  | 0 => seedP c d
  | 1 => block 0 d
  | j+2 => lit ((j:ℚ)+1) * f (d+j) * initialP c d j

def ratioP (d j l : ℕ) := f (d+l) * lit (((j:ℚ)+l+1)/(((l:ℚ)+1)*(l+2)))

def coefP (c : Corner) (d j : ℕ) : ℕ → Poly
  | 0 => initialP c d j
  | 1 => match j with
    | 0 => -block 0 d
    | k+1 => -lit ((k:ℚ)+1) * initialP c (d+1) k
  | l+2 => ratioP d j l * coefP c d j l

def divisor := Poly.r * (1-Poly.t)

def denominator := divisor ^ 181 * block 0 25

noncomputable section
variable {r t T K : ℝ} {n : ℕ} {s : Strip}

@[local simp] private lemma eval_zero : Poly.eval r t T 0 = 0 := by
  change Poly.eval r t T (lit (0:ℕ)) = 0
  simp

@[local simp] private lemma eval_one : Poly.eval r t T 1 = 1 := by
  change Poly.eval r t T (lit (1:ℕ)) = 1
  simp

private lemma eval_horner (p : List ℤ) : (horner p).eval r t T = P.row t p := by
  unfold P.row
  induction p with
  | nil => simp [horner,Dense.eval]
  | cons a p ih => simp [horner,Dense.eval,ih]

private lemma eval_base (p : List ℤ) (a b : Bool) :
    (baseP p a b).eval r t T = (root a:ℝ)*(1+t*P.row t p/(den:ℝ)) + err b := by
  simp [baseP,eval_horner,div_eq_mul_inv]

private lemma interpolate (p : Bool → ℚ) (x : ℝ) (h : (p false:ℝ) < p true)
    (hl : (p false:ℝ) ≤ x) (hu : x ≤ p true) :
    ∃ w : Bool → ℝ, (∀ b, 0 ≤ w b) ∧ (∑ b, w b) = 1 ∧ ∑ b, w b * p b = x := by
  have hd := sub_pos.mpr h
  refine ⟨fun b => (if b then x-p false else (p true:ℝ)-x)/(p true-p false),?_,?_,?_⟩
  · intro b
    apply div_nonneg _ hd.le
    split
    · exact sub_nonneg.mpr hl
    · exact sub_nonneg.mpr hu
  all_goals simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false]; field_simp; ring

private def avg (w : Corner → ℝ) (g : Corner → ℝ) := ∑ c, w c * g c

private lemma avg_const {w : Corner → ℝ} (hw : ∑ c, w c = 1) (x : ℝ) :
    avg w (fun _ => x) = x := by rw [avg,← sum_mul,hw,one_mul]

private lemma avg_mul (w : Corner → ℝ) (a : ℝ) (g : Corner → ℝ) :
    avg w (fun c => a * g c) = a * avg w g := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun c _ => mul_left_comm _ _ _

private lemma avg_right (w : Corner → ℝ) (g : Corner → ℝ) (a : ℝ) :
    avg w (fun c => g c * a) = avg w g * a := by simp only [avg,sum_mul,mul_assoc]

private lemma avg_sub (w : Corner → ℝ) (g h : Corner → ℝ) :
    avg w (fun c => g c - h c) = avg w g - avg w h := by
  simp only [avg,mul_sub,sum_sub_distrib]

private lemma avg_sum (w : Corner → ℝ) (m : ℕ) (g : ℕ → Corner → ℝ) :
    avg w (fun c => ∑ i ∈ range m, g i c) = ∑ i ∈ range m, avg w (g i) := by
  simp only [avg,mul_sum]
  exact sum_comm

private structure Weights (n : ℕ) (w : Corner → ℝ) : Prop where
  nonneg : ∀ c, 0 ≤ w c
  mass : ∑ c, w c = 1
  first : ∀ r T, avg w (fun c => (baseP coeff₀ c.1 c.2.1).eval r (1/n) T) = moment n 0 0 0
  second : ∀ r T, avg w (fun c => (baseP coeff₁ c.1 c.2.2).eval r (1/n) T) = moment n 0 1 0

private lemma weights (hn : 41 ≤ (n:ℝ)) : ∃ w, Weights n w := by
  have h₀ := abs_le.mp (error₀ hn)
  have h₁ := abs_le.mp (error₁ hn)
  obtain ⟨a,ha,ma,ea⟩ := interpolate root (√(π/2)) (by norm_num [root])
    (Real.le_sqrt_of_sq_le (by norm_num [root];linarith only [pi_gt_d20]))
    (Real.sqrt_le_iff.mpr ⟨by norm_num [root], by norm_num [root];linarith only [pi_lt_d20]⟩)
  obtain ⟨b,hb,mb,eb⟩ := interpolate err (moment n 0 0 0 - base₀ (1/n)) (by norm_num [err])
    (by simpa [err] using h₀.1) (by simpa [err] using h₀.2)
  obtain ⟨d,hd,md,ed⟩ := interpolate err (moment n 0 1 0 - base₁ (1/n)) (by norm_num [err])
    (by simpa [err] using h₁.1) (by simpa [err] using h₁.2)
  refine ⟨fun c => a c.1 * b c.2.1 * d c.2.2,fun c =>
    mul_nonneg (mul_nonneg (ha _) (hb _)) (hd _),?_,?_,?_⟩
  · simp only [Fintype.sum_prod_type,← mul_sum,md,mb,ma,mul_one]
  · intro r T
    simp only [avg,Fintype.sum_prod_type,eval_base]
    unfold base₀ approx at eb
    simp only [Fintype.sum_bool] at ma mb md ea eb ⊢
    linear_combination (1+(1/(n:ℝ))*P.row (1/n) coeff₀/den)*(b true+b false)*(d true+d false)*ea +
      (a true+a false)*(d true+d false)*eb +
      (moment n 0 0 0-√(π/2)*(1+(1/(n:ℝ))*P.row (1/n) coeff₀/den))*(d true+d false)*ma +
      √(π/2)*(1+(1/(n:ℝ))*P.row (1/n) coeff₀/den)*(d true+d false)*mb + moment n 0 0 0*md
  · intro r T
    simp only [avg,Fintype.sum_prod_type,eval_base]
    unfold base₁ approx at ed
    simp only [Fintype.sum_bool] at ma mb md ea ed ⊢
    linear_combination (1+(1/(n:ℝ))*P.row (1/n) coeff₁/den)*(b true+b false)*(d true+d false)*ea +
      (a true+a false)*(b true+b false)*ed +
      (moment n 0 1 0-√(π/2)*(1+(1/(n:ℝ))*P.row (1/n) coeff₁/den))*(b true+b false)*ma +
      √(π/2)*(1+(1/(n:ℝ))*P.row (1/n) coeff₁/den)*(b true+b false)*md + moment n 0 1 0*mb

private lemma eval_f (k : ℕ) : (f k).eval r t T = 1+((k:ℝ)-1)*t := by simp [f]

private lemma block_pos (ht : 0 ≤ t) (ht' : t < 1) (a m : ℕ) :
    0 < (block a m).eval r t T := by
  induction m with
  | zero => simp [block]
  | succ m ih =>
    rw [block,Poly.eval_mul,eval_f]
    exact mul_pos ih (by nlinarith [Nat.cast_nonneg (α := ℝ) (a+m)])

lemma denominator_pos (hr : 0 < r) (ht : 0 ≤ t) (ht' : t < 1) :
    0 < denominator.eval r t T := by
  rw [denominator,Poly.eval_mul,Poly.eval_pow,divisor,Poly.eval_mul,Poly.eval_r,Poly.eval_sub,
    Poly.eval_t]
  exact mul_pos (pow_pos (mul_pos hr (by simpa using sub_pos.mpr ht')) _) (block_pos ht ht' 0 25)

private lemma join (a m : ℕ) :
    (block 0 a).eval r t T * (block a m).eval r t T = (block 0 (a+m)).eval r t T := by
  induction m with
  | zero => simp [block]
  | succ m ih => rw [block,Poly.eval_mul,← mul_assoc,ih,← Nat.add_assoc,block,Poly.eval_mul,zero_add]

variable {w : Corner → ℝ}

private lemma f_at (k : ℕ) : (f k).eval r (1/n) T = 1+((k:ℝ)-1)/n := by rw [eval_f];ring

private lemma fs_at (k : ℕ) : (f (k+1)).eval r (1/n) T = 1+(k:ℝ)/n := by
  rw [f_at,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]

private lemma seed_exact (hn : 3 < (n:ℝ)) (hw : Weights n w) (d : ℕ) :
    avg w (fun c => (seedP c d).eval r (1/n) T) =
      (block 0 d).eval r (1/n) T * moment n 0 d 0 := by
  induction d using Nat.twoStepInduction with
  | zero => simp only [seedP,hw.first,block,eval_one,one_mul]
  | one =>
    simp only [seedP,Poly.eval_mul,avg_mul,hw.second,block,eval_one,one_mul]
  | more d ih _ =>
    simp only [seedP,Poly.eval_mul,Poly.eval_pow,avg_mul,ih]
    rw [block,block,Poly.eval_mul,Poly.eval_mul,zero_add,zero_add,fs_at,f_at,q_zero hn]
    have hp : 0 < 1+(d:ℝ)/n := by positivity
    field_simp

private lemma initial_exact (hn : 3 < (n:ℝ)) (hw : Weights n w) (d j : ℕ) :
    avg w (fun c => (initialP c d j).eval r (1/n) T) =
      (block 0 (d+j)).eval r (1/n) T * moment n 0 (d+j) j := by
  induction j using Nat.twoStepInduction with
  | zero => exact seed_exact hn hw d
  | one =>
    have hp : 0 < (n:ℝ) := by linarith
    have hf : 0 < 1+((d:ℝ)-1)/n := by field_simp; linarith
    simp only [initialP,avg_const hw.mass]
    rw [block,Poly.eval_mul,zero_add,f_at,q_one hn,mul_assoc,mul_one_div,div_self hf.ne',mul_one]
  | more j ih _ =>
    simp only [initialP,Poly.eval_mul,Poly.eval_lit,avg_mul,ih,Rat.cast_add,Rat.cast_one,Rat.cast_natCast]
    rw [← Nat.add_assoc,block,block,Poly.eval_mul,Poly.eval_mul,zero_add,zero_add,fs_at,f_at,
      q_pair hn (by omega : j ≤ d+j)]
    have hp : 0 < 1+((d+j:ℕ):ℝ)/n := by positivity
    field_simp

private lemma ratio_exact (d j l : ℕ) :
    (ratioP d j l).eval r (1/n) T = (ratio (invDim n) d j l:ℝ) := by
  rw [ratioP,Poly.eval_mul,Poly.eval_lit,f_at,ratio,invDim]
  push_cast
  ring

private lemma coef_exact (hn : 3 < (n:ℝ)) (hw : Weights n w) (d j l : ℕ) :
    avg w (fun c => (coefP c d j l).eval r (1/n) T) =
      (block 0 (d+j)).eval r (1/n) T * coef n (d+j) j l := by
  induction l using Nat.twoStepInduction with
  | zero => rw [coef];exact initial_exact hn hw d j
  | one =>
    rw [coef,coef,factor,Nat.cast_zero,zero_add,div_one]
    have hp : 0 < 1+((d+j:ℕ):ℝ)/n := by positivity
    cases j with
    | zero =>
      simp only [coefP,Poly.eval_neg,avg_const hw.mass,Nat.add_zero] at hp ⊢
      rw [q_one hn (d+1)]
      push_cast
      rw [add_sub_cancel_right]
      field_simp
    | succ j =>
      simp only [coefP,Poly.eval_mul,Poly.eval_neg,Poly.eval_lit,avg_mul,initial_exact hn hw,
        Rat.cast_add,Rat.cast_one,Rat.cast_natCast]
      rw [show d+1+j = d+(j+1) by omega,q_pair hn (by omega : j ≤ d+(j+1))]
      field_simp
  | more l ih _ =>
    simp only [coefP,Poly.eval_mul,avg_mul,ratio_exact,ih]
    rw [coef_step hn]
    ring

end

def ps (g : ℕ → Poly) : ℕ → Poly
  | 0 => 0
  | k+1 => ps g k + g k

def gc : ℕ → Poly
  | 0 => 1
  | 1 => 0
  | l+2 => ratioP 0 0 l * gc l

/-- The partial derivative acts on the original x power, before inserting
the diagonal. The common denominator is unchanged in both cases. -/
def mono (dx : Bool) (l : ℕ) :=
  let j := if dx then l-1 else l
  (if dx then lit l else 1) * (((Poly.r^2-1)*Poly.T)^j * divisor^(181-j))

def momentP (dx : Bool) (c : Corner) (m j : ℕ) :=
  block m (25-m) * ps (fun l => mono dx l * coefP c (m-j) j l) 182

def GP (dx : Bool) := block 0 25 * ps (fun l => mono dx l * gc l) 182

def guideP (s : Strip) (γ : ℚ) := ps (fun i => lit (guideCoef s γ i) * Poly.T^i) 3

noncomputable section
variable {r t T K : ℝ} {n : ℕ} {s : Strip} {w : Corner → ℝ}

attribute [local simp] eval_zero eval_one

private lemma eval_ps (g : ℕ → Poly) (k : ℕ) :
    (ps g k).eval r t T = ∑ i ∈ range k, (g i).eval r t T := by
  induction k with
  | zero => simp [ps]
  | succ k ih => rw [ps,Poly.eval_add,ih,sum_range_succ]

private lemma gc_exact (l : ℕ) :
    (gc l).eval r (1/n) T = (Gcoef (invDim n) l:ℝ) := by
  induction l using Nat.twoStepInduction with
  | zero | one => simp [gc,Gcoef]
  | more l ih _ => rw [gc,Poly.eval_mul,ratio_exact,ih,Gcoef_step,Rat.cast_mul]

private lemma divisor_exact (hn : 3 < (n:ℝ)) (hk : 0 < K) :
    0 < divisor.eval (√K) (1/n) T ∧
      K*T-T = divisor.eval (√K) (1/n) T * axis n K T := by
  have hp : 0 < (n:ℝ) := by linarith
  have hq : 0 < (n:ℝ)-1 := by linarith
  rw [divisor,Poly.eval_mul,Poly.eval_r,Poly.eval_sub,eval_one,Poly.eval_t]
  constructor
  · exact mul_pos (sqrt_pos.mpr hk) (sub_pos.mpr ((div_lt_one hp).mpr (by linarith)))
  rw [axis,regularA]
  field_simp

private def basis (dx : Bool) (l : ℕ) (x : ℝ) : ℝ :=
  if dx then (l:ℝ)*x^(l-1) else x^l

private lemma mono_exact (hn : 3 < (n:ℝ)) (hk : 0 < K) (dx : Bool) {l : ℕ} (hl : l < 182) :
    (mono dx l).eval (√K) (1/n) T =
      divisor.eval (√K) (1/n) T ^ 181 * basis dx l (axis n K T) := by
  have he := (divisor_exact (T := T) hn hk).2
  cases dx <;>
    simp only [mono,Bool.false_eq_true,ite_false,ite_true,Poly.eval_mul,Poly.eval_pow,
      Poly.eval_T,Poly.eval_sub,Poly.eval_r,eval_one,Poly.eval_lit,Rat.cast_natCast,
      sq_sqrt hk.le,sub_mul,one_mul,he,mul_pow,basis]
  · rw [mul_right_comm,← pow_add,Nat.add_sub_of_le (by omega : l ≤ 181)]
  rw [mul_right_comm (divisor.eval _ _ _ ^ _),← pow_add,Nat.add_sub_of_le (by omega : l-1 ≤ 181)]
  ring

private def select (dx : Bool) (g : ℝ → ℝ) (x : ℝ) := if dx then deriv g x else g x

private lemma select_exact (dx : Bool) (g : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    select dx (fun y => ∑ l ∈ range k, g l*y^l) x =
      ∑ l ∈ range k, basis dx l x * g l := by
  cases dx
  · simp only [select,basis,Bool.false_eq_true,ite_false]
    exact sum_congr rfl fun l _ => mul_comm (g l) (x^l)
  change deriv _ _ = _
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro l _
  refine (((hasDerivAt_id' x).pow l).const_mul (g l)).congr_deriv ?_
  simp [basis,mul_comm]

private lemma denom_eq (r t T : ℝ) :
    denominator.eval r t 0 = divisor.eval r t T ^ 181 * (block 0 25).eval r t T := by
  have h (k : ℕ) : (block 0 k).eval r t 0 = (block 0 k).eval r t T := by
    induction k with
    | zero => simp [block]
    | succ k ih => rw [block,Poly.eval_mul,Poly.eval_mul,ih,eval_f,eval_f]
  rw [denominator,Poly.eval_mul,Poly.eval_pow,h]
  simp only [divisor,Poly.eval_mul,Poly.eval_r,Poly.eval_sub,eval_one,Poly.eval_t]

private lemma moment_exact (hn : 3 < (n:ℝ)) (hk : 0 < K) (hw : Weights n w)
    (dx : Bool) {m j : ℕ} (hm : m ≤ 25) (hj : j ≤ m) :
    avg w (fun c => (momentP dx c m j).eval (√K) (1/n) T) =
      denominator.eval (√K) (1/n) 0 * select dx (series n m j 182) (axis n K T) := by
  simp only [momentP,Poly.eval_mul,eval_ps,avg_mul,avg_sum,coef_exact hn hw,Nat.sub_add_cancel hj]
  rw [denom_eq _ _ T]
  unfold series
  rw [select_exact,mul_sum,mul_sum]
  apply sum_congr rfl
  intro l hl
  rw [mono_exact hn hk dx (mem_range.mp hl)]
  have he := join (r := √K) (t := 1/n) (T := T) m (25-m)
  rw [Nat.add_sub_of_le hm] at he
  rw [← he]
  ring

private lemma G_exact (hn : 3 < (n:ℝ)) (hk : 0 < K) (dx : Bool) :
    (GP dx).eval (√K) (1/n) T =
      denominator.eval (√K) (1/n) 0 * select dx (Gseries n 182) (axis n K T) := by
  simp only [GP,Poly.eval_mul,eval_ps,gc_exact]
  rw [denom_eq _ _ T]
  unfold Gseries
  rw [select_exact,mul_sum,mul_sum]
  apply sum_congr rfl
  intro l hl
  rw [mono_exact hn hk dx (mem_range.mp hl)]
  ring

private lemma guide_eval (s : Strip) (γ : ℚ) :
    (guideP s γ).eval r t T = guide s γ T := by
  simp only [guideP,eval_ps,Poly.eval_mul,Poly.eval_lit,Poly.eval_pow,Poly.eval_T,guide_exact]

end

def mixedP (dx : Bool) (c : Corner) (i a b : ℕ) :=
  ps (fun j => (lit (i.choose j)*(Poly.r*Poly.t)^j) *
    (Poly.T^(i-j)*momentP dx c (i+a+b) (j+b))) (i+1)

def expandP (dx : Bool) (c : Corner) (k : ℕ) (h : ℕ → Poly) (a b : ℕ) :=
  ps (fun i => h i * mixedP dx c i a b) (k+1)

noncomputable section
variable {r t T K : ℝ} {n : ℕ} {s : Strip} {w : Corner → ℝ}

private lemma expand_exact (hn : 3 < (n:ℝ)) (hk : 0 < K) (hw : Weights n w)
    (dx : Bool) {k a b : ℕ} (h : ℕ → Poly) (hsize : k+a+b ≤ 25) :
    avg w (fun c => (expandP dx c k h a b).eval (√K) (1/n) T) =
    denominator.eval (√K) (1/n) 0 *
      ((if dx then expandPolyX else expandPoly) n K T (axis n K T) k
        (fun i => (h i).eval (√K) (1/n) T) a b) := by
  let D := denominator.eval (√K) (1/n) 0
  have hmix (i : ℕ) (hi : i < k+1) :
      avg w (fun c => (mixedP dx c i a b).eval (√K) (1/n) T) =
      D*((if dx then mixedPolyX else mixedPoly) n K T (axis n K T) i a b) := by
    simp only [mixedP,eval_ps,Poly.eval_mul,Poly.eval_lit,Rat.cast_natCast,Poly.eval_r,
      Poly.eval_pow,Poly.eval_t,Poly.eval_T,avg_mul,avg_sum]
    have he : (if dx then mixedPolyX else mixedPoly) n K T (axis n K T) i a b =
        ∑ j ∈ range (i+1), ((i.choose j:ℝ)*(√K/n)^j)*
          (T^(i-j)*select dx (series n (i+a+b) (j+b) 182) (axis n K T)) := by
      cases dx <;> rfl
    rw [he,mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [moment_exact hn hk hw dx (by omega : i+a+b ≤ 25) (by omega : j+b ≤ i+a+b),mul_one_div]
    unfold D
    ring
  simp only [expandP,eval_ps,Poly.eval_mul,avg_sum,avg_mul]
  have he : (if dx then expandPolyX else expandPoly) n K T (axis n K T) k
      (fun i => (h i).eval (√K) (1/n) T) a b =
      ∑ i ∈ range (k+1), (h i).eval (√K) (1/n) T *
        (if dx then mixedPolyX else mixedPoly) n K T (axis n K T) i a b := by
    cases dx <;> rfl
  rw [he,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [hmix i (mem_range.mp hi)]
  exact mul_left_comm _ D _

open Filter Topology

private lemma avg_bound (hw : Weights n w) {a : ℝ} {g : Corner → ℝ} (h : ∀ c, |g c| ≤ a) :
    |avg w g| ≤ a := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← avg_const hw.mass a]
  apply sum_le_sum
  intro c _
  rw [abs_mul,abs_of_nonneg (hw.nonneg c)]
  exact mul_le_mul_of_nonneg_left (h c) (hw.nonneg c)

private lemma avg_deriv {g : Corner → ℝ → ℝ} (h : ∀ c, DifferentiableAt ℝ (g c) T) :
    HasDerivAt (fun y => avg w (fun c => g c y)) (avg w (fun c => deriv (g c) T)) T := by
  exact HasDerivAt.fun_sum fun c _ => (h c).hasDerivAt.const_mul (w c)

private lemma avg_one (hw : Weights n w) {a b : ℝ} {g : Corner → ℝ → ℝ}
    (h : ∀ c, One (g c) a b) : One (fun y => avg w (fun c => g c y)) a b := by
  refine ⟨fun y hy => avg_bound hw (fun c => (h c).val y hy),fun y hy =>
    (avg_deriv (w := w) (fun c => (h c).diff y hy)).differentiableAt,?_⟩
  intro y hy
  rw [(avg_deriv (w := w) (fun c => (h c).diff y hy)).deriv]
  exact avg_bound hw fun c => (h c).slope y hy

private lemma avg_two (hw : Weights n w) {a b d : ℝ} {g : Corner → ℝ → ℝ}
    (h : ∀ c, Two (g c) a b d) : Two (fun y => avg w (fun c => g c y)) a b d := by
  have hnear (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
      ∀ᶠ x in 𝓝 y, ∀ c, DifferentiableAt ℝ (g c) x :=
    eventually_all.mpr fun c => (h c).near y hy
  have hdd (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (deriv (fun x => avg w (fun c => g c x)))
        (avg w (fun c => deriv (deriv (g c)) y)) y :=
    (avg_deriv (g := fun c => deriv (g c)) (fun c => (h c).diff₂ y hy)).congr_of_eventuallyEq
      ((hnear y hy).mono fun _ hx => (avg_deriv hx).deriv)
  refine ⟨avg_one hw (fun c => (h c).toOne),fun y hy => (hnear y hy).mono
    (fun _ hx => (avg_deriv hx).differentiableAt), fun y hy => (hdd y hy).differentiableAt,?_⟩
  intro y hy
  rw [(hdd y hy).deriv]
  exact avg_bound hw fun c => (h c).slope₂ y hy

end

def xP : Strip → Poly
  | .first => lit (400/83)*(Poly.r-1)-1
  | .second => (lit 200*Poly.r-lit 282)*lit (1/59)-1
  | .third => lit (2/45)*(lit 100*Poly.r-lit 200)-1

def yP : Strip → Poly
  | .first | .second => lit 60*Poly.t-1
  | .third => lit 70*Poly.t-1

def chebP (p : Poly) : ℕ → Poly
  | 0 => 1
  | 1 => p
  | i+2 => lit 2*p*chebP p (i+1)-chebP p i

def fieldP (s : Strip) (k : ℕ) :=
  ps (fun i => ps (fun j =>
    lit (weight s i j k)*chebP (xP s) i*chebP (yP s) j) (nt s)) (nr s)

def HP (s : Strip) (k : ℕ) := fieldP s (1+k)
def CP (s : Strip) (k : ℕ) := fieldP s (2+degree s+k)
def BP (s : Strip) (k : ℕ) := fieldP s (3+2*degree s+k)

/-- Signed numerators before any coefficient norm. All use one denominator;
in the second only the differentiated terms use the shifted x power. -/
def numerator₁ (s : Strip) (c : Corner) :=
  fieldP s 0 * GP false - (Poly.T*expandP false c (degree s) (HP s) 1 0 -
    (1-Poly.t)*Poly.r*expandP false c (degree s) (HP s) 0 1) -
    momentP false c 0 0 * guideP s bias

def numerator₂ (s : Strip) (c : Corner) :=
  fieldP s 0 * GP true - (Poly.T*expandP true c (degree s) (HP s) 1 0 -
    (1-Poly.t)*Poly.r*expandP true c (degree s) (HP s) 0 1) -
    Poly.r*expandP false c (degree s) (CP s) 1 0 -
    momentP true c 0 0 * guideP s bias

def numerator₃ (s : Strip) (c : Corner) :=
  Poly.r*expandP false c (degree s) (CP s) 0 1 - expandP false c (degree s) (BP s) 0 0

noncomputable section
variable {r t T K : ℝ} {n : ℕ} {s : Strip} {w : Corner → ℝ}

attribute [local simp] eval_zero eval_one

private lemma cheb_eval (p : Poly) (i : ℕ) :
    (chebP p i).eval r t T = cheb (p.eval r t T) i := by
  induction i using Nat.twoStepInduction with
  | zero | one => simp [chebP,cheb]
  | more i h₀ h₁ =>
    rw [chebP,Poly.eval_sub,Poly.eval_mul,Poly.eval_mul,Poly.eval_lit,h₀,h₁,cheb]
    push_cast
    rfl

lemma field_eval (s : Strip) (k : ℕ) :
    (fieldP s k).eval r t T = field s r t k := by
  have hx : (xP s).eval r t T = xCoord s r := by
    cases s <;> norm_num [xP,xCoord] <;> ring
  have hy : (yP s).eval r t T = yCoord s t := by
    cases s <;> norm_num [yP,yCoord]
  simp only [fieldP,eval_ps,Poly.eval_mul,Poly.eval_lit,cheb_eval,hx,hy,field]

/-- Strict positivity on the entire closed source rectangles, including
the limiting dimension t=0 and both endpoints in the radius coordinate. -/
theorem positive (h : rectangle s r t) : 0 < denominator.eval r t T := by
  apply denominator_pos <;> cases s <;> simp only [rectangle] at h <;>
    obtain ⟨hl,hu,ht,ht'⟩ := h <;> linarith

def quotient (p : Poly) (r t T : ℝ) := p.eval r t T / denominator.eval r t 0

private lemma from_cleared (hs : s.Covers n K) (w : Corner → ℝ)
    (p : Corner → Poly) (u : ℝ)
    (he : avg w (fun c => (p c).eval (√K) (1/n) T) = denominator.eval (√K) (1/n) 0 * u) :
    avg w (fun c => quotient (p c) (√K) (1/n) T) = u := by
  unfold quotient avg
  simp only [← mul_div_assoc,← sum_div]
  exact (div_eq_iff (positive (T := 0) (covers_rectangle hs)).ne').mpr
    (he.trans (mul_comm _ _))

private lemma exact₁ (hs : s.Covers n K) (hw : Weights n w) :
    avg w (fun c => quotient (numerator₁ s c) (√K) (1/n) T) =
      N1 s n K (L s n K) bias (degree s) (H s n K) T := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hk := zero_lt_one.trans hs.2.1
  have hd := degree_le s
  apply from_cleared hs
  simp only [numerator₁,Poly.eval_sub,Poly.eval_mul,Poly.eval_T,Poly.eval_r,Poly.eval_t,eval_one,
    avg_sub,avg_const hw.mass,avg_mul,avg_right,guide_eval,G_exact hn hk,
    expand_exact hn hk hw false (HP s) (by omega : degree s+1+0 ≤ 25),
    expand_exact hn hk hw false (HP s) (by omega : degree s+0+1 ≤ 25),
    moment_exact hn hk hw false (by decide : 0 ≤ 25) (le_refl 0),HP,field_eval,N1,L,
    select,Bool.false_eq_true,ite_false]
  unfold H
  ring

private lemma exact₂ (hs : s.Covers n K) (hw : Weights n w) :
    avg w (fun c => quotient (numerator₂ s c) (√K) (1/n) T) =
      N2 s n K (L s n K) bias (degree s) (H s n K) (C s n K) T := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hk := zero_lt_one.trans hs.2.1
  have hd := degree_le s
  apply from_cleared hs
  simp only [numerator₂,Poly.eval_sub,Poly.eval_mul,Poly.eval_T,Poly.eval_r,Poly.eval_t,eval_one,
    avg_sub,avg_const hw.mass,avg_mul,avg_right,guide_eval,G_exact hn hk,
    expand_exact hn hk hw true (HP s) (by omega : degree s+1+0 ≤ 25),
    expand_exact hn hk hw true (HP s) (by omega : degree s+0+1 ≤ 25),
    expand_exact hn hk hw false (CP s) (by omega : degree s+1+0 ≤ 25),
    moment_exact hn hk hw true (by decide : 0 ≤ 25) (le_refl 0),HP,CP,field_eval,N2,L,
    select,Bool.false_eq_true,ite_false,ite_true]
  unfold H C
  ring

private lemma exact₃ (hs : s.Covers n K) (hw : Weights n w) :
    avg w (fun c => quotient (numerator₃ s c) (√K) (1/n) T) =
      N3 n K (degree s) (C s n K) (B s n K) T := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hk := zero_lt_one.trans hs.2.1
  have hd := degree_le s
  apply from_cleared hs
  simp only [numerator₃,Poly.eval_sub,Poly.eval_mul,Poly.eval_r,avg_sub,avg_mul,
    expand_exact hn hk hw false (CP s) (by omega : degree s+0+1 ≤ 25),
    expand_exact hn hk hw false (BP s) (by omega : degree s+0+0 ≤ 25),
    CP,BP,field_eval,N3,Bool.false_eq_true,ite_false]
  unfold C B
  ring

/-- The convex weights are independent of T. In particular this combination
can be made *after* certifying the two derivatives of each signed row. -/
theorem first (hs : s.Covers n K) {a b d : ℝ}
    (h : ∀ c, Two (quotient (numerator₁ s c) (√K) (1/n)) a b d) :
    Two (N1 s n K (L s n K) bias (degree s) (H s n K)) a b d := by
  obtain ⟨w,hw⟩ := weights hs.1
  simpa only [exact₁ hs hw] using avg_two hw h

theorem second (hs : s.Covers n K) {a b : ℝ}
    (h : ∀ c, One (quotient (numerator₂ s c) (√K) (1/n)) a b) :
    One (N2 s n K (L s n K) bias (degree s) (H s n K) (C s n K)) a b := by
  obtain ⟨w,hw⟩ := weights hs.1
  simpa only [exact₂ hs hw] using avg_one hw h

theorem third (hs : s.Covers n K) {a b : ℝ}
    (h : ∀ c, One (quotient (numerator₃ s c) (√K) (1/n)) a b) :
    One (N3 n K (degree s) (C s n K) (B s n K)) a b := by
  obtain ⟨w,hw⟩ := weights hs.1
  simpa only [exact₃ hs hw] using avg_one hw h

end
end SphericalCovering.AngularLoss.Exterior.C16.Substitution
