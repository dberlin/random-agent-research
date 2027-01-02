module

public import AngularMiddleProof.Family46Residual

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
open AngularBands Exterior Exterior.C14 IntegerMatrix Finset
open Set (Icc)

/-! Exact coefficient comparison for the concrete signed residual. The
shift in each differentiated term is applied *after* differentiating the
moment. The two upper indices 1121 and 1122 are exclusive. -/

namespace Radial

def shift (d : ℕ) (f : ℕ → ℝ) (i : ℕ) := if d ≤ i then f (i-d) else 0

def M (m j i : ℕ) : ℝ := if i < 1122 then coef 46 m j i else 0

def X (m j i : ℕ) : ℝ := if i < 1121 then ((i:ℝ)+1)*coef 46 m j (i+1) else 0

def G (i : ℕ) : ℝ := if i < 1121 then ((i:ℝ)+1)*C16.Gcoef (invDim 46) (i+1) else 0

end Radial
open Radial

/-- Exact signed coefficients in the radial variable; `family` retains
its original dyadic power rows evaluated at z = 2K−13. -/
def uxCoeff (K : ℝ) (i : ℕ) : ℝ :=
  family.L K * G i - X 0 0 i + ∑ k ∈ range 31, ∑ j ∈ range (k+1),
    Family.w 46 K k j * ((K-1)*family.h K k*shift (k-j) (X (k+1) (j+1)) i -
      family.h K k*shift (k-j+1) (X (k+1) j) i - family.c K k*shift (k-j) (M (k+1) j) i)

def tableCoeff (K : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range 25, coeff₂ uxTable.denominator uxTable.rows i j * (2*K-13)^j

namespace Radial

private def eval (r : ℝ) (f : ℕ → ℝ) := ∑ i ∈ range 1152, f i*r^i

variable (r : ℝ)

private lemma shift_zero (f : ℕ → ℝ) : shift 0 f = f := by
  funext i
  simp [shift]

private lemma eval_shift {d n : ℕ} (hd : d+n ≤ 1152) (f : ℕ → ℝ) :
    eval r (shift d (fun i => if i < n then f i else 0)) =
      r^d * ∑ i ∈ range n, f i*r^i := by
  unfold eval
  rw [← sum_subset (range_mono hd) (f := fun i => shift d
    (fun i => if i < n then f i else 0) i*r^i) (by
      intro i _ hi
      have hi' := mt mem_range.mpr hi
      simp only [shift,ite_eq_left (show d ≤ i by omega),ite_eq_right (show ¬ i-d < n by omega),zero_mul])]
  rw [sum_range_add,sum_eq_zero (s := range d) (by
    intro i hi
    rw [shift,ite_eq_right (not_le.mpr (mem_range.mp hi)),zero_mul]),zero_add,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [shift,ite_eq_left (Nat.le_add_right d i),Nat.add_sub_cancel_left,ite_eq_left (mem_range.mp hi),pow_add]
  ring

private lemma eval_G : eval r G = deriv (C16.Gseries 46 1122) r := by
  rw [C16.deriv_Gseries 46 1121]
  unfold G
  simpa only [shift_zero,pow_zero,one_mul] using
    eval_shift r (by decide : 0+1121 ≤ 1152) (fun i => ((i:ℝ)+1)*C16.Gcoef (invDim 46) (i+1))

private lemma eval_X {d : ℕ} (hd : d ≤ 31) (m j : ℕ) :
    eval r (shift d (X m j)) = r^d * deriv (series 46 m j 1122) r := by
  unfold X
  rw [eval_shift r (show d+1121 ≤ 1152 by omega),(series_deriv 46 m j 1121 r).deriv,series]
  refine congrArg (r^d * ·) ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coef]
  field_simp

private lemma eval_M {d : ℕ} (hd : d ≤ 30) (m j : ℕ) :
    eval r (shift d (M m j)) = r^d * series 46 m j 1122 r :=
  eval_shift r (show d+1122 ≤ 1152 by omega) (coef 46 m j)

private lemma eval_sum (n : ℕ) (f : ℕ → ℕ → ℝ) :
    eval r (fun i => ∑ k ∈ range n, f k i) = ∑ k ∈ range n, eval r (f k) := by
  simp only [eval,sum_mul]
  rw [sum_comm]

private lemma eval_sub (f g : ℕ → ℝ) :
    eval r (fun i => f i-g i) = eval r f-eval r g := by
  simp only [eval,sub_mul,sum_sub_distrib]

private lemma eval_mul (a : ℝ) (f : ℕ → ℝ) :
    eval r (fun i => a*f i) = a*eval r f := by
  simp only [eval,mul_sum,mul_assoc]

private lemma eval_add (f g : ℕ → ℝ) :
    eval r (fun i => f i+g i) = eval r f+eval r g := by
  simp only [eval,add_mul,sum_add_distrib]

end Radial

/-- All 1152 possible powers, including the high powers absent from the
dyadic table, enter the comparison. This is an identity on the full line. -/
theorem taylorUx_eq (K r : ℝ) :
    taylorUx K r = ∑ i ∈ range 1152, uxCoeff K i*r^i := by
  have hx : Radial.eval r (X 0 0) = deriv (series 46 0 0 1122) r := by
    simpa only [shift_zero,pow_zero,one_mul] using
      eval_X r (by decide : 0 ≤ 31) 0 0
  change taylorUx K r = Radial.eval r (uxCoeff K)
  unfold taylorUx partialForm uxCoeff
  rw [eval_add,eval_sub,eval_mul,eval_G,hx,eval_sum]
  refine congrArg₂ (· + ·) rfl ?_
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [eval_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul,eval_sub,eval_sub,eval_mul,eval_mul,eval_mul,eval_X r (by omega),
    eval_X r (by omega),eval_M r (by omega),pow_succ]
  ring

theorem uxTable_eq (K r : ℝ) :
    uxTable.eval K r = ∑ i ∈ range 1152, tableCoeff K i*r^i := by
  have hn : uxTable.rows.length = 132 := by decide +kernel
  unfold ResidualTable.eval Transform.eval
  change (∑ i ∈ range 132, ∑ j ∈ range 25,
    coeff₂ uxTable.denominator uxTable.rows i j * r^i * (2*K-13)^j) = _
  rw [← sum_subset (range_mono (by decide : 132 ≤ 1152))
    (f := fun i => tableCoeff K i*r^i) (by
      intro i _ hi
      have hh : uxTable.rows.length ≤ i := hn ▸ le_of_not_gt (mt mem_range.mpr hi)
      simp [tableCoeff,coeff₂,List.getElem?_eq_none hh])]
  refine sum_congr rfl fun i _ => ?_
  rw [tableCoeff,sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem fits_of_charge (h : ∀ K ∈ Icc (6:ℝ) 7,
    (∑ i ∈ range 1152, |uxCoeff K i - tableCoeff K i| * (2.33^i + (i:ℝ)*2.33^(i-1))) ≤ 2e-18) :
    uxTable.Fits := by
  intro K hk
  refine ⟨1152,fun i => uxCoeff K i - tableCoeff K i,h K hk,fun r => ?_⟩
  rw [taylorUx_eq,uxTable_eq,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => (sub_mul _ _ _).symm

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
