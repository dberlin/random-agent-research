module
public import CubeDegree
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Polynomial.Basic
@[expose] public section
namespace PartialComposition.Disk
open Polynomial Metric Finset
open scoped Classical
noncomputable section
variable {R M : ℝ} {p : ℂ[X]}

theorem inside (r : 0<R) (h : ∀ z : ℂ,‖z‖=R → ‖p.eval z‖ ≤ M) :
    ∀ z : ℂ,‖z‖≤R → ‖p.eval z‖ ≤ M := by
  intro z t
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U:=ball 0 R) isBounded_ball
    p.differentiable.diffContOnCl (fun w hw => h w ?_) ?_
  · simpa [frontier_ball _ r.ne'] using hw
  · simpa [closure_ball _ r.ne'] using t

theorem remainder (r : 0<R) (h : ∀ z : ℂ,‖z‖≤R → ‖p.eval z‖ ≤ M) :
    ∀ z : ℂ,‖z‖≤R → ‖p.divX.eval z‖ ≤ M*(2/R) := by
  apply inside r; intro z hz
  have a := congrArg (eval z) p.divX_mul_X_add
  simp only [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero] at a
  rw [← mul_div_assoc,le_div_iff₀ r,← hz,← norm_mul,show p.divX.eval z*z=p.eval z-p.eval 0 by rw [← a]; ring]
  exact (norm_sub_le ..).trans (by linarith [h z hz.le,h 0 (by simpa using r.le)])

def partialSum (N : ℕ) (p : ℂ[X]) : ℂ := ∑ k ∈ range N,p.coeff k

theorem partial_succ (N : ℕ) (p : ℂ[X]) : partialSum (N+1) p=p.eval 0+partialSum N p.divX := by
  simp only [partialSum,sum_range_succ',coeff_divX,coeff_zero_eq_eval_zero,add_comm]

theorem tail (N : ℕ) (r : 1≤R) (h : ∀ z : ℂ,‖z‖≤R → ‖p.eval z‖≤M) :
    ‖p.eval 1-partialSum N p‖ ≤ M*(2/R)^N := by
  induction N generalizing M p with
  | zero => simpa [partialSum] using h 1 (by simpa using r)
  | succ N ih =>
    have e := congrArg (eval 1) p.divX_mul_X_add
    simp only [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero,mul_one] at e
    rw [partial_succ,← e,add_comm (p.divX.eval 1),add_sub_add_left_eq_sub,pow_succ',← mul_assoc]
    exact ih (remainder (by linarith) h)

theorem sum_bound (N : ℕ) (r : 4≤R) (p0 : 0≤M) (h : ∀ z : ℂ,‖z‖≤R → ‖p.eval z‖≤M) :
    ‖partialSum N p‖ ≤ M*(1+4/R) := by
  induction N generalizing M p with
  | zero =>
    have : 0<R := by linarith
    simp [partialSum]; positivity
  | succ N ih =>
    have q : 0<R := by linarith
    have e := ih (mul_nonneg p0 (by positivity)) (remainder q h)
    rw [partial_succ]; apply (norm_add_le ..).trans
    apply (add_le_add (h 0 (by simpa using q.le)) e).trans
    have l : 4/R ≤ 1 := (div_le_one q).mpr r
    calc
      _ ≤ M + M*(2/R)*2 := by gcongr; linarith
      _ = _ := by ring

def Poly (f : ℂ → ℂ) := ∃ p : ℂ[X],∀ z,f z=p.eval z

def series (f : ℂ → ℂ) : ℂ[X] := if h : Poly f then h.choose else 0

theorem series_of {f : ℂ → ℂ} (h : ∀ z,f z=p.eval z) : series f=p := by
  have g : Poly f := ⟨p,h⟩
  rw [series,dite_eq_left g]; exact Polynomial.funext fun z => (g.choose_spec z).symm.trans (h z)

theorem Poly.eval {f : ℂ → ℂ} (h : Poly f) (z : ℂ) : (series f).eval z=f z := by
  rw [series,dite_eq_left h,← h.choose_spec]

theorem series_add {f g : ℂ → ℂ} (a : Poly f) (b : Poly g) :
    series (fun z => f z+g z)=series f+series g := series_of fun z => by rw [eval_add,a.eval,b.eval]

#print axioms tail
#print axioms sum_bound
end
end PartialComposition.Disk
