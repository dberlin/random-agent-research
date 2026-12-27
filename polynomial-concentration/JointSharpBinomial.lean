module

public import LayerTrace
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section
noncomputable section
namespace JointSharp
open Finset

variable {N k r : ℕ}

def central (r : ℕ) : ℝ := r.centralBinom / (4:ℝ)^r

theorem central_pos (r : ℕ) : 0 < central r :=
  div_pos (Nat.cast_pos.mpr (Nat.centralBinom_pos _)) (by positivity)

private theorem step (r : ℕ) :
    (2*(r:ℝ)+2)*central (r+1) = (2*(r:ℝ)+1)*central r := by
  have h : ((r:ℝ)+1)*(r+1).centralBinom = 2*(2*(r:ℝ)+1)*r.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ r
  unfold central
  rw [pow_succ]
  field_simp
  linarith only [h]

/-- Two elementary Wallis bounds, including level zero. -/
theorem wallis (r : ℕ) : 1 ≤ (4*(r:ℝ)+1)*central r^2 ∧ ((r:ℝ)+1)*central r^2 ≤ 1 := by
  induction r with
  | zero => simp [central]
  | succ r ih =>
    have h := congrArg (fun a : ℝ => a^2) (step r)
    have hp : 0 < (2*(r:ℝ)+2)^2 := by positivity
    push_cast
    constructor <;> apply le_of_mul_le_mul_left _ hp
    · linarith only [mul_le_mul_of_nonneg_left ih.1 hp.le,
        congrArg (fun a : ℝ => (4*(r:ℝ)+5)*a) h,sq_nonneg (central r)]
    · linarith only [mul_le_mul_of_nonneg_left ih.2 hp.le,
        congrArg (fun a : ℝ => ((r:ℝ)+2)*a) h,
        show 0 ≤ (3*(r:ℝ)+2)*central r^2 by positivity]

private theorem decreasing : Antitone central := by
  apply antitone_nat_of_succ_le
  intro r
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(r:ℝ)+2)
  linarith only [step r,central_pos r]

private theorem partial_sum (l : ℕ) :
    (∑ r ∈ range (l+1), central r) = (2*(l:ℝ)+1)*central l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]; linarith only [step l]

def term (N r : ℕ) : ℝ := (N.choose r:ℝ)^2 / (2*N).choose (2*r)

def mass (N k : ℕ) := ∑ r ∈ range (k/4+1), term N r

private theorem factorization (hr : r ≤ N) :
    term N r * central N = central r * central (N-r) := by
  have hc (s : ℕ) : central s = ((2*s).factorial:ℝ) / (s.factorial * (s.factorial:ℝ)) / 4^s := by
    rw [central,Nat.centralBinom_eq_two_mul_choose,Nat.cast_choose ℝ (by omega),
      show 2*s-s=s by omega]
  rw [term,Nat.cast_choose ℝ hr,Nat.cast_choose ℝ (by omega),show 2*N-2*r=2*(N-r) by omega,
    hc,hc,hc,show (4:ℝ)^N=4^r*4^(N-r) by rw [← pow_add,Nat.add_sub_of_le hr]]
  field_simp

theorem term_bounds (hr : 2*r ≤ N) : central r ≤ term N r ∧ term N r ≤ 3*central r := by
  have h := factorization (by omega : r ≤ N)
  have hp := central_pos r
  constructor <;> apply le_of_mul_le_mul_right _ (central_pos N) <;> rw [h]
  · exact mul_le_mul_of_nonneg_left (decreasing (Nat.sub_le ..)) hp.le
  rw [mul_comm 3,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (central_pos _).le)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*(N:ℝ)+1)
  have hle : 4*(N:ℝ)+1 ≤ 9*(((N-r:ℕ):ℝ)+1) := by
    exact_mod_cast (show 4*N+1 ≤ 9*((N-r)+1) by omega)
  linarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg (central (N-r))),
    (wallis (N-r)).2,(wallis N).1]

theorem mass_bounds (hk : k ≤ 2*N) :
    Real.sqrt ((k:ℝ)+1) ≤ 3*mass N k ∧ mass N k ≤ 6*Real.sqrt ((k:ℝ)+1) := by
  let l := k/4
  have ht (r) (hr : r ∈ range (l+1)) := term_bounds (N := N) (r := r)
    (by have := mem_range.mp hr; unfold l at *; omega)
  have hl : (2*(l:ℝ)+1)*central l ≤ mass N k := by
    rw [← partial_sum]; exact sum_le_sum fun r hr => (ht r hr).1
  have hu : mass N k ≤ 3*((2*(l:ℝ)+1)*central l) := by
    rw [← partial_sum,mul_sum]; exact sum_le_sum fun r hr => (ht r hr).2
  have hp := central_pos l
  have ha : (k:ℝ)+1 ≤ 4*((l:ℝ)+1) := by exact_mod_cast (show k+1 ≤ 4*(l+1) by unfold l; omega)
  have hb : (l:ℝ) ≤ k := by exact_mod_cast (show l ≤ k by unfold l; omega)
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 3))
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have hc : ((k:ℝ)+1)*(4*l+1) ≤ 9*(2*(l:ℝ)+1)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 4*(l:ℝ)+1)]
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (central l)),
      mul_le_mul_of_nonneg_left (wallis l).1 (by positivity : 0 ≤ (k:ℝ)+1)]
  · refine hu.trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow 6,Real.sq_sqrt (by positivity)]
    linarith only [hb,mul_le_mul_of_nonneg_left (wallis l).2 (by positivity : 0 ≤ (l:ℝ)+1),
      show 0 ≤ (4*(l:ℝ)+3)*central l^2 by positivity]

end JointSharp
#check JointSharp.mass_bounds
#print axioms JointSharp.term_bounds
#print axioms JointSharp.mass_bounds
