module

public import SliceGap

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Amplifier
open Polynomial

/-- Once outside [-1,1], the first differences increase by at least
    twice the overshoot at each step. -/
lemma growth (a : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    1 + (a:ℝ)^2*u ≤ (Chebyshev.T ℝ a).eval (1+u) := by
  let f (n : ℕ) := (Chebyshev.T ℝ n).eval (1+u)
  have step (n : ℕ) : f (n+1+1) = 2*(1+u)*f (n+1)-f n := by
    unfold f
    push_cast
    rw [show (n:ℤ)+1+1=n+2 by ring,Chebyshev.T_add_two]
    simp only [eval_sub,eval_mul,eval_X,eval_ofNat]
  have both (n : ℕ) : 1+(n:ℝ)^2*u ≤ f n ∧ (2*(n:ℝ)+1)*u ≤ f (n+1)-f n := by
    induction n with
    | zero => norm_num [f]
    | succ n ih =>
      obtain ⟨h,e⟩ := ih
      have m : 1+((n:ℝ)+1)^2*u ≤ f (n+1) := by linarith only [h,e]
      have d : 1 ≤ f (n+1) := le_trans (le_add_of_nonneg_right (by positivity)) m
      change 1+((n+1:ℕ):ℝ)^2*u ≤ f (n+1) ∧ (2*((n+1:ℕ):ℝ)+1)*u ≤ f (n+1+1)-f (n+1)
      rw [Nat.cast_add,Nat.cast_one,step]
      exact ⟨m,by linarith only [e,mul_le_mul_of_nonneg_left d hu]⟩
  exact (both a).1

def high (a B : ℕ) := (Chebyshev.T ℝ a).eval (1+1/(B:ℝ))

def amp (a B : ℕ) (z : ℝ) :=
  (high a B - (Chebyshev.T ℝ a).eval (1+(1-z)/B))/(high a B+1)

variable {a B : ℕ}

lemma at_zero (a B : ℕ) : amp a B 0 = 0 := by simp [amp,high]

lemma on_range (pos : 0 < B) (fit : B ≤ a^2) {z : ℝ} (lower : 1 ≤ z) (upper : z ≤ B) :
    1/3 ≤ amp a B z ∧ amp a B z ≤ 1 := by
  have p : 0 < (B:ℝ) := by exact_mod_cast pos
  have h : 2 ≤ high a B := by
    refine le_trans ?_ (growth a (u:=1/(B:ℝ)) (by positivity))
    have h : (1:ℝ) ≤ (a:ℝ)^2*(1/(B:ℝ)) := by
      rw [← mul_div_assoc,mul_one,one_le_div p]
      exact_mod_cast fit
    linarith only [h]
  have mid : |1+(1-z)/(B:ℝ)| ≤ 1 := by
    have left : -1 ≤ (1-z)/(B:ℝ) := (le_div_iff₀ p).mpr (by linarith)
    have right : (1-z)/(B:ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) p.le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨u,v⟩ := abs_le.mp (Chebyshev.abs_eval_T_real_le_one (a:ℤ) mid)
  have d : 0 < high a B+1 := by linarith
  rw [amp,le_div_iff₀ d,div_le_iff₀ d]
  constructor <;> linarith

lemma bounded (pos : 0 < B) (fit : B ≤ a^2) {z : ℕ} (small : z ≤ B) :
    0 ≤ amp a B z ∧ amp a B z ≤ 1 := by
  cases z with
  | zero => simp [at_zero]
  | succ z =>
    obtain ⟨p,q⟩ := on_range pos fit (z:=((z+1:ℕ):ℝ)) (by simp) (by exact_mod_cast small)
    exact ⟨le_trans (by norm_num) p,q⟩

lemma degree {I X : Type} {c : I → X → ℝ} {f : X → ℝ} {d : ℕ} (h : Deg c d f) (a B : ℕ) :
    Deg c (a*d) (fun x => amp a B (f x)) := by
  have ev (P : ℝ[X]) {g : X → ℝ} (hg : Deg c d g) :
      Deg c (P.natDegree*d) (fun z => P.eval (g z)) := by
    simp only [eval_eq_sum_range]
    exact Deg.sum _ _ fun i hi => ((hg.pow i).smul _).mono
      (Nat.mul_le_mul_right _ (by simpa using hi))
  have t := ev (Chebyshev.T ℝ a) ((Deg.constant 1).add (((Deg.constant 1).sub h).div (B:ℝ)))
  rw [Chebyshev.natDegree_T,Int.natAbs_natCast] at t
  exact ((Deg.constant (high a B)).sub t).div _

end PartialComposition.Quantum.Amplifier
