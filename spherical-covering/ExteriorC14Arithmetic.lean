module

public import ExteriorC14
public import ExteriorIBP

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C14
open Diagonal SignedTangent Real Set Finset

/-! A C14 coefficient belongs to the rational span of 1 and the two
initial moments. Combining in this basis permits exact cancellation between
rows, including cancellation of the uncertainty in the initial moments.
The two natural indices used by the evaluator are d = m-j and j, so every
recursive call is a valid moment. -/

structure Affine where
  c : ℚ
  u : ℚ
  v : ℚ

namespace Affine

def number (q : ℚ) : Affine := ⟨q,0,0⟩
def scale (a : Affine) (q : ℚ) : Affine := ⟨q*a.c,q*a.u,q*a.v⟩
def add (a b : Affine) : Affine := ⟨a.c+b.c,a.u+b.u,a.v+b.v⟩

def center (a : Affine) (u v : ℚ) := a.c+a.u*u+a.v*v

def error (a : Affine) (e : ℚ) := (|a.u|+|a.v|)*e

noncomputable def eval (a : Affine) (n : ℕ) : ℝ :=
  a.c+a.u*moment n 0 0 0+a.v*moment n 0 1 0

variable (a b : Affine) (n : ℕ)

@[simp] lemma eval_number (q : ℚ) : (number q).eval n = q := by simp [eval,number]
@[simp] lemma eval_scale (q : ℚ) : (a.scale q).eval n = q*a.eval n := by
  simp only [eval,scale,Rat.cast_mul]
  ring
@[simp] lemma eval_add : (a.add b).eval n = a.eval n+b.eval n := by
  simp only [eval,add,Rat.cast_add]
  ring

end Affine

/-- The constant order column q(d,0). -/
def seed (t : ℚ) : ℕ → Affine
  | 0 => ⟨0,1,0⟩
  | 1 => ⟨0,0,1⟩
  | d+2 => (seed t d).scale ((1+((d:ℚ)-1)*t)/(1+d*t))

/-- The initial value q(d+j,j). -/
def initial (t : ℚ) (d : ℕ) : ℕ → Affine
  | 0 => seed t d
  | 1 => .number (1/(1+((d:ℚ)-1)*t))
  | j+2 => (initial t d j).scale (((j:ℚ)+1)/(1+((d:ℚ)+j)*t))

def ratio (t : ℚ) (d j l : ℕ) :=
  (1+((d:ℚ)+l-1)*t)*(j+(l:ℚ)+1)/(((l:ℚ)+1)*(l+2))

def coefficient (t : ℚ) (d j : ℕ) : ℕ → Affine
  | 0 => initial t d j
  | 1 => (initial t (d+1) (j+1)).scale (-(1+((d:ℚ)+j)*t))
  | l+2 => (coefficient t d j l).scale (ratio t d j l)

/-- Prefix of the Taylor series at a rational abscissa. -/
def prefixAt (t z : ℚ) (d j : ℕ) : ℕ → Affine
  | 0 => .number 0
  | l+1 => (prefixAt t z d j l).add ((coefficient t d j l).scale (z^l))

def invDim (n : ℕ) : ℚ := 1/(n:ℚ)

variable {n : ℕ}

lemma seed_eval (hn : 3 < (n:ℝ)) (d : ℕ) : (seed (invDim n) d).eval n = moment n 0 d 0 := by
  induction d using Nat.twoStepInduction with
  | zero => simp [seed,Affine.eval]
  | one => simp [seed,Affine.eval]
  | more d ih _ =>
    rw [seed,Affine.eval_scale,ih,q_zero hn d]
    push_cast [invDim]
    ring

lemma initial_eval (hn : 3 < (n:ℝ)) (d j : ℕ) :
    (initial (invDim n) d j).eval n = moment n 0 (d+j) j := by
  induction j using Nat.twoStepInduction with
  | zero => exact seed_eval hn d
  | one =>
    rw [initial,Affine.eval_number,q_one hn d]
    push_cast [invDim]
    ring
  | more j ih _ =>
    rw [initial,Affine.eval_scale,ih,← Nat.add_assoc,q_pair hn (by omega : j ≤ d+j)]
    push_cast [invDim]
    ring

private lemma q_raise (hn : 3 < (n:ℝ)) (d j : ℕ) :
    moment n 0 (d+j+2) j = (1+((d:ℝ)-1)/n)*moment n 0 (d+j) j/(1+((d:ℝ)+j)/n) := by
  induction j using Nat.twoStepInduction with
  | zero => simpa using q_zero hn d
  | one =>
    rw [show d+1+2 = d+2+1 by omega,q_one hn (d+2),q_one hn d]
    have hp : 0 < (n:ℝ) := by linarith
    have h : 0 < (n:ℝ)+d-1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have he : 0 < 1+((d:ℝ)-1)/n := by field_simp;linarith
    push_cast
    rw [show (d:ℝ)+2-1 = d+1 by ring,mul_one_div,div_self he.ne']
  | more j ih _ =>
    rw [← Nat.add_assoc,q_pair hn (by omega : j ≤ d+j+2),ih,q_pair hn (by omega : j ≤ d+j)]
    push_cast
    ring

/-- Exact two-step recurrence in (C14), derived from the integral rather
than imposing a differential equation on a formal power series. -/
lemma coef_step (hn : 3 < (n:ℝ)) (d j l : ℕ) :
    coef n (d+j) j (l+2) = (ratio (invDim n) d j l:ℝ) * coef n (d+j) j l := by
  induction l generalizing d j with
  | zero =>
    rw [coef,coef,coef,coef,q_pair hn (by omega : j ≤ d+j+2),q_raise hn]
    unfold ratio invDim factor
    push_cast
    have h₁ : 0 < 1+((d:ℝ)+j)/n := by positivity
    have h₂ : 0 < 1+((d:ℝ)+j+2)/n := by positivity
    field_simp
    ring
  | succ l ih =>
    rw [coef]
    nth_rw 2 [coef]
    rw [show d+j+2 = (d+1)+(j+1) by omega,ih]
    unfold ratio invDim
    push_cast
    field_simp
    ring

lemma coefficient_eval (hn : 3 < (n:ℝ)) (d j l : ℕ) :
    (coefficient (invDim n) d j l).eval n = coef n (d+j) j l := by
  induction l using Nat.twoStepInduction with
  | zero => exact initial_eval hn d j
  | one =>
    rw [coefficient,Affine.eval_scale,initial_eval hn,coef,coef,
      show (d+1)+(j+1) = d+j+2 by omega]
    unfold factor invDim
    push_cast
    ring
  | more l ih _ => rw [coefficient,Affine.eval_scale,ih,coef_step hn]

lemma prefix_eval (hn : 3 < (n:ℝ)) (z : ℚ) (d j l : ℕ) :
    (prefixAt (invDim n) z d j l).eval n = series n (d+j) j l z := by
  induction l with
  | zero => simp [prefixAt,series]
  | succ l ih =>
    rw [prefixAt,Affine.eval_add,Affine.eval_scale,coefficient_eval hn,ih,series,series,
      sum_range_succ,Rat.cast_pow,mul_comm ((z:ℝ)^l)]

/-- Rational intervals on the two independent constants. -/
structure Seeds (n : ℕ) (u v e : ℚ) : Prop where
  first : |moment n 0 0 0-u| ≤ (e:ℝ)
  second : |moment n 0 1 0-v| ≤ (e:ℝ)

variable {u v e : ℚ}

lemma Seeds.affine (hs : Seeds n u v e) (a : Affine) :
    |a.eval n-(a.center u v:ℝ)| ≤ (a.error e:ℝ) := by
  unfold Affine.eval Affine.center Affine.error
  push_cast
  rw [show (a.c:ℝ)+a.u*moment n 0 0 0+a.v*moment n 0 1 0-(a.c+a.u*(u:ℝ)+a.v*(v:ℝ)) =
    a.u*(moment n 0 0 0-u)+a.v*(moment n 0 1 0-v) by ring,add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hs.first (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hs.second (abs_nonneg _))

/-- A signed affine approximation with an independent truncation radius. -/
structure Estimate where
  main : Affine
  tail : ℚ

namespace Estimate

def add (a b : Estimate) : Estimate := ⟨a.main.add b.main,a.tail+b.tail⟩
def scale (a : Estimate) (q : ℚ) : Estimate := ⟨a.main.scale q,|q| * a.tail⟩
def test (a : Estimate) (u v e tol : ℚ) : Bool :=
  decide (|a.main.center u v|+a.main.error e+a.tail ≤ tol)

def Contains (a : Estimate) (n : ℕ) (x : ℝ) : Prop := |x-a.main.eval n| ≤ (a.tail:ℝ)

variable {a b : Estimate} {x y : ℝ}

lemma Contains.add (ha : a.Contains n x) (hb : b.Contains n y) : (a.add b).Contains n (x+y) := by
  simp only [Contains,Estimate.add,Affine.eval_add,Rat.cast_add]
  rw [show x+y-(a.main.eval n+b.main.eval n) = (x-a.main.eval n)+(y-b.main.eval n) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

lemma Contains.scale (ha : a.Contains n x) (q : ℚ) : (a.scale q).Contains n (q*x) := by
  simp only [Contains,Estimate.scale,Affine.eval_scale,Rat.cast_mul,Rat.cast_abs,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

lemma Contains.bound (ha : a.Contains n x) (hs : Seeds n u v e) {tol : ℚ} (ht : a.test u v e tol) :
    |x| ≤ (tol:ℝ) := by
  have h : |a.main.center u v| + a.main.error e + a.tail ≤ tol := of_decide_eq_true ht
  have hr : |(a.main.center u v:ℝ)|+(a.main.error e:ℝ)+(a.tail:ℝ) ≤ (tol:ℝ) := by exact_mod_cast h
  unfold Contains at ha
  linarith only [hr,ha,hs.affine a.main,abs_sub_abs_le_abs_sub x (a.main.eval n),
    abs_sub_abs_le_abs_sub (a.main.eval n) (a.main.center u v:ℝ)]

end Estimate

def evaluator (n d j k : ℕ) (z u v e : ℚ) : Estimate :=
  let a := coefficient (invDim n) d j k
  ⟨prefixAt (invDim n) z d j k,(|a.center u v|+a.error e)*z^k⟩

theorem evaluator_contains (hn : 3 < (n:ℝ)) (hs : Seeds n u v e)
    {z : ℚ} (hx : (z:ℝ) ∈ band n) (hz : 0 ≤ z) (d j k : ℕ) :
    (evaluator n d j k z u v e).Contains n (moment n z (d+j) j) := by
  have hz' : 0 ≤ (z:ℝ) := by exact_mod_cast hz
  simp only [Estimate.Contains,evaluator,prefix_eval hn,Rat.cast_mul,Rat.cast_add,Rat.cast_abs,Rat.cast_pow]
  refine (truncation hn hx hz' (Nat.le_add_left j d) k).trans ?_
  rw [radius,← coefficient_eval hn]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz' k)
  let a := coefficient (invDim n) d j k
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub (a.eval n) (a.center u v:ℝ)).trans (hs.affine a))

end SphericalCovering.AngularLoss.Exterior.C14
