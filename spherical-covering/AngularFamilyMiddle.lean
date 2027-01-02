module

public import AngularFamilyAssembly
public import AngularRootIntegerMatrix

/-! The three coordinates are `z = 2*K-13`, `u = r/2.33` for the moving
axis `r`, and `y = x/3.5`. The two left charts use the quadratic projection
bound, not the smaller rectangle of the point calibration. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Mid
open Real Set AngularBands Exterior
open Finset (range)
open Exterior.C16.Cone (diffAt)

abbrev Plane := List (List ℤ)
abbrev Powers := List Plane

noncomputable def eval (dr dx : ℕ) (p : Powers) (z u y : ℝ) :=
  ∑ l ∈ range p.length, z^l * Transform.eval dr dx (IntegerMatrix.coeff₂ (2^64) (p[l]?.getD [])) u y

/-- The approximation error belongs to the polynomial replay. The much
smaller correction budget in `MiddleControl` is not used to pay for it. -/
def Fits (dr dx : ℕ) (d e : Powers) : Prop :=
  ∀ K ∈ Icc (6:ℝ) 7, ∀ r ∈ Icc (0:ℝ) 2.33, ∀ x ∈ Icc (-3.5:ℝ) 3.5, x ≠ r →
    |diffAt r (diffAt r (family.rawU 46 K r)) x - eval dr dx d (2*K-13) (r/2.33) (x/3.5)| ≤ 0.025 ∧
    |diffAt r (family.rawV 46 K r) x - eval dr dx e (2*K-13) (r/2.33) (x/3.5)| ≤ 0.025

inductive Chart where
  | far | left | near | positive
  deriving DecidableEq

namespace Chart

def lo : Chart → ℤ
  | .far => -4
  | .left => -3
  | .near => -2
  | .positive => 0

def hi : Chart → ℤ
  | .far => -3
  | .left => -2
  | .near => 0
  | .positive => 4

def cap : Chart → ℕ
  | .far => 4
  | .left => 6
  | _ => 1

def num : Chart → ℤ
  | .far => 3
  | .left => 5
  | _ => 1

noncomputable def top (b : Chart) : ℝ := (b.num:ℝ)/b.cap

lemma top_pos (b : Chart) : 0 < b.top := by cases b <;> norm_num [top,num,cap]
lemma width (b : Chart) : (b.lo:ℝ)/4 < (b.hi:ℝ)/4 := by cases b <;> norm_num [lo,hi]

def Side (b : Chart) (x : ℝ) := if b = .positive then 0 ≤ x else x < 0

theorem cover {K T x : ℝ} (hk : K ∈ Icc (6:ℝ) 7) (ht : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (-3.5:ℝ) 3.5) (hp : T ≤ 1-(√K-x)^2/(2*46)) :
    ∃ b : Chart, axis 46 K T/2.33 ∈ Icc (0:ℝ) b.top ∧
      x/3.5 ∈ Icc ((b.lo:ℝ)/4) ((b.hi:ℝ)/4) ∧ b.Side x := by
  have hs : 2.44 ≤ √K := le_sqrt_of_sq_le (by linarith only [hk.1])
  have hr : axis 46 K T/2.33 ≤ T := by
    have h := (Family.axis_initial (covers hk) (right_mem_Icc.mpr zero_le_one)).2
    rw [← Family.speed_mul, mul_one] at h
    rw [← Family.speed_mul,div_le_iff₀' (by norm_num : (0:ℝ) < 2.33)]
    exact mul_le_mul_of_nonneg_right h ht.1
  have hr₀ := div_nonneg (Family.axis_initial (covers hk) ht).1 (by norm_num : (0:ℝ) ≤ 2.33)
  rcases le_or_gt x (-2.625) with h|h
  · have hq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5.065)
      (by linarith only [hs,h] : 5.065 ≤ √K-x) 2
    refine ⟨.far,⟨hr₀,hr.trans ?_⟩,?_,?_⟩ <;>
      norm_num [top,num,cap,lo,hi,Side,mem_Icc] <;> (try constructor) <;> linarith only [hp,hq,h,hx.1]
  rcases le_or_gt x (-1.75) with h'|h'
  · have hq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4.19)
      (by linarith only [hs,h'] : 4.19 ≤ √K-x) 2
    refine ⟨.left,⟨hr₀,hr.trans ?_⟩,?_,?_⟩ <;>
      norm_num [top,num,cap,lo,hi,Side,mem_Icc] <;> (try constructor) <;> linarith only [hp,hq,h,h']
  rcases lt_or_ge x 0 with h''|h''
  · refine ⟨.near,⟨hr₀,hr.trans ?_⟩,?_,h''⟩ <;>
      norm_num [top,num,cap,lo,hi,mem_Icc] <;> (try constructor) <;> linarith only [ht.2,h',h'']
  refine ⟨.positive,⟨hr₀,hr.trans ?_⟩,?_,h''⟩ <;>
    norm_num [top,num,cap,lo,hi,mem_Icc] <;> (try constructor) <;> linarith only [ht.2,h'',hx.2]

end Chart
end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Mid
