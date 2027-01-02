module

public import ExteriorConeBandSweep
public import ExteriorConeSweepTransfer
public import ExteriorConeSharpAllowance

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
open Laurent Backward Set Finset

namespace Finish

def scale (a : ℤ) (d : ℕ) (p : ℕ → Band) (k : ℕ) := times (rat a d) (p k)

def twice (p : Table) (k : ℕ) : Band :=
  if k = 0 then p.band k else p.band k + p.band k

def A (e c : Table) (k : ℕ) := scale 16 121 (twice e) k - scale 4 11 (twice c) k

def theta (s : Strip) := match s with | .first => 33 | _ => (22:ℤ)

def J (s : Strip) (a c : Table) (k : ℕ) :=
  scale 4 11 (twice a) k + scale (theta s) 100 c.band k

def D (m : Table) := scale 4 11 (twice m)

def error (b : Table) (p : ℕ → Band) :=
  Z.Bank.total (fun k => charge 9 (b.band k - p k)) 32

noncomputable section
variable {u v : ℂ} {X x : ℝ} {a b c : Table} {f g z : ℕ → ℂ}

def coeff (f : ℕ → ℂ) (k : ℕ) := if k = 0 then f k else f k + f k

lemma twice_eval (hf : Decodes u v X a f) (k : ℕ) :
    Realizes u v X 9 (twice a k) (coeff f k) := by
  unfold twice coeff
  split
  · exact hf.eval k
  · exact (hf.eval k).add (hf.eval k)

lemma poly_coeff (f : ℕ → ℂ) (x : ℝ) : poly (coeff f) x = reduced 31 (sweep f) x := by
  simp only [poly,series,coeff,Nat.add_one_ne_zero,ite_false,ite_true,Complex.add_re,
    reduced,sweep,Nat.reduceSub,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show i+2-1 = i+1 by omega]
  ring

lemma poly_scale (t : ℝ) (f : ℕ → ℂ) (x : ℝ) :
    poly (fun k => (t:ℂ)*f k) x = t*poly f x := by
  simp only [poly,series,Complex.re_ofReal_mul,mul_add,mul_sum,mul_assoc]

lemma poly_add (f g : ℕ → ℂ) (x : ℝ) :
    poly (fun k => f k+g k) x = poly f x+poly g x := by
  simp only [poly,series,Complex.add_re,add_mul,sum_add_distrib]
  ring

lemma poly_sub (f g : ℕ → ℂ) (x : ℝ) :
    poly (fun k => f k-g k) x = poly f x-poly g x := by
  simp only [poly,series,Complex.sub_re,sub_mul,sum_sub_distrib]
  ring

variable (hz : Decodes u v X b z) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hX : |X| ≤ 1)
    (hx : x ∈ Icc (-2.25:ℝ) 3.25)
include hz hu hv hX hx

lemma approx {p : ℕ → Band} (hp : ∀ k, Realizes u v X 9 (p k) (f k)) :
    |poly z x - poly f x| ≤ (error b p:ℝ) := by
  rw [error,Z.Bank.total_eq]
  push_cast
  exact poly_error hz.eval hp hu hv hX hx

lemma approx_A (hf : Decodes u v X a f) (hg : Decodes u v X c g) :
    |poly z x - Sweep.A 31 (sweep f) (sweep g) x| ≤ (error b (A a c):ℝ) := by
  have h : |poly z x - poly (fun k => ((16/121:ℝ):ℂ)*coeff f k - ((4/11:ℝ):ℂ)*coeff g k) x| ≤
      (error b (A a c):ℝ) := by
    refine approx hz hu hv hX hx fun k => Realizes.sub ((twice_eval hf k).times ?_)
      ((twice_eval hg k).times ?_)
    · simpa using (eval_rat (s := 25) (w := 127) u v 16 (b := 121) (by decide))
    · simpa using (eval_rat (s := 25) (w := 127) u v 4 (b := 11) (by decide))
  rw [poly_sub,poly_scale,poly_scale,poly_coeff,poly_coeff] at h
  convert h using 2
  unfold Sweep.A
  congr 1
  ring

lemma approx_J (s : Strip) (hf : Decodes u v X a f) (hg : Decodes u v X c g) :
    |poly z x - Sweep.J 31 (sweep f) (fun j => (g j).re) s.b.theta x| ≤ (error b (J s a c):ℝ) := by
  have h : |poly z x - poly (fun k => ((4/11:ℝ):ℂ)*coeff f k + (s.b.theta:ℂ)*g k) x| ≤
      (error b (J s a c):ℝ) := by
    refine approx hz hu hv hX hx fun k => Realizes.add ((twice_eval hf k).times ?_)
      ((hg.eval k).times ?_)
    · simpa using (eval_rat (s := 25) (w := 127) u v 4 (b := 11) (by decide))
    · have he : (s.b.theta:ℂ) = ((theta s:ℤ):ℂ)/(100:ℕ) := by
        cases s <;> norm_num [Strip.b,theta]
      rw [he]
      exact eval_rat _ _ _ (by decide)
  rw [poly_add,poly_scale,poly_scale,poly_coeff] at h
  convert h using 2
  unfold Sweep.J poly
  congr 1
  ring

lemma approx_D (hf : Decodes u v X a f) :
    |poly z x - Sweep.D 31 (sweep f) x| ≤ (error b (D a):ℝ) := by
  have h : |poly z x - poly (fun k => ((4/11:ℝ):ℂ)*coeff f k) x| ≤ (error b (D a):ℝ) := by
    refine approx hz hu hv hX hx fun k => (twice_eval hf k).times ?_
    simpa using (eval_rat (s := 25) (w := 127) u v 4 (b := 11) (by decide))
  rw [poly_scale,poly_coeff] at h
  convert h using 2
  unfold Sweep.D
  congr 1
  ring

end
end Finish
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
