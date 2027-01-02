module

public import AngularFamilyValue
public import AngularFamilyCoeffs
public import AngularMiddleProof.Family46Value

/-! Coefficient comparison for the signed value residual. The last
possible power is 1121 + 31, one higher than for the partial derivative.
The table comparison works for any cutoff and also applies to balance. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
open AngularBands Exterior Exterior.C14 IntegerMatrix Finset Radial
open Set (Icc)

namespace ResidualTable
variable (p : ResidualTable) {n : ℕ}

/-- One coefficient in the radial variable, still a signed polynomial in z. -/
def radialCoeff (K : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range (p.dz+1), coeff₂ p.denominator p.rows i j * (2*K-13)^j

theorem eval_eq_sum (hp : p.dr < n) (hl : p.rows.length = p.dr+1) (K r : ℝ) :
    p.eval K r = ∑ i ∈ range n, p.radialCoeff K i*r^i := by
  unfold eval Transform.eval
  rw [← sum_subset (range_mono (show p.dr+1 ≤ n from hp))
    (f := fun i => p.radialCoeff K i*r^i) (by
      intro i _ hi
      have hh : p.rows.length ≤ i := hl ▸ le_of_not_gt (mt mem_range.mpr hi)
      simp [radialCoeff,coeff₂,List.getElem?_eq_none hh])]
  refine sum_congr rfl fun i _ => ?_
  rw [radialCoeff,sum_mul]
  exact sum_congr rfl fun j _ => by ring

/-- The independent signed charge includes every Taylor index, not just
those represented in the rounded table. -/
theorem fit_of_charge {F : ℝ → ℝ → ℝ} {a : ℝ → ℕ → ℝ}
    (hp : p.dr < n) (hl : p.rows.length = p.dr+1)
    (he : ∀ K r, F K r = ∑ i ∈ range n, a K i*r^i)
    (hc : ∀ K ∈ Icc (6:ℝ) 7, (∑ i ∈ range n,
      |a K i-p.radialCoeff K i| * 2.33^i * (1+(i:ℝ)^2)) ≤ 2e-18) : p.FitsJet F := by
  intro K hk
  refine ⟨n,fun i => a K i-p.radialCoeff K i,hc K hk,fun r => ?_⟩
  rw [he,p.eval_eq_sum hp hl,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => (sub_mul _ _ _).symm

end ResidualTable

namespace Radial

def guide (i : ℕ) : ℝ := if i < 1122 then C16.Gcoef (invDim 46) i else 0

private def total (r : ℝ) (a : ℕ → ℝ) := ∑ i ∈ range 1153, a i*r^i

variable (r : ℝ)

private lemma total_shift {d : ℕ} (hd : d ≤ 31) (a : ℕ → ℝ) :
    total r (shift d (fun i => if i < 1122 then a i else 0)) =
      r^d * ∑ i ∈ range 1122, a i*r^i := by
  unfold total
  rw [← sum_subset (range_mono (show d+1122 ≤ 1153 by omega)) (f := fun i => shift d
    (fun i => if i < 1122 then a i else 0) i*r^i) (by
      intro i _ hi
      have hi' := mt mem_range.mpr hi
      simp only [shift,ite_eq_left (show d ≤ i by omega),
        ite_eq_right (show ¬ i-d < 1122 by omega),zero_mul])]
  rw [sum_range_add,sum_eq_zero (s := range d) (by
    intro i hi
    rw [shift,ite_eq_right (not_le.mpr (mem_range.mp hi)),zero_mul]),zero_add,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [shift,ite_eq_left (Nat.le_add_right d i),Nat.add_sub_cancel_left,
    ite_eq_left (mem_range.mp hi),pow_add]
  ring

private lemma total_M {d : ℕ} (hd : d ≤ 31) (m j : ℕ) :
    total r (shift d (M m j)) = r^d * series 46 m j 1122 r :=
  total_shift r hd (coef 46 m j)

private lemma total_sum (n : ℕ) (f : ℕ → ℕ → ℝ) :
    total r (fun i => ∑ k ∈ range n, f k i) = ∑ k ∈ range n, total r (f k) := by
  simp only [total,sum_mul]
  rw [sum_comm]

private lemma total_mul (b : ℝ) (f : ℕ → ℝ) :
    total r (fun i => b*f i) = b*total r f := by
  simp only [total,mul_sum,mul_assoc]

private lemma total_sub (f g : ℕ → ℝ) :
    total r (fun i => f i-g i) = total r f-total r g := by
  simp only [total,sub_mul,sum_sub_distrib]

private lemma total_add (f g : ℕ → ℝ) :
    total r (fun i => f i+g i) = total r f+total r g := by
  simp only [total,add_mul,sum_add_distrib]

end Radial

/-- Exact signed radial coefficient of the value polynomial. -/
def uCoeff (K : ℝ) (i : ℕ) :=
  family.L K*guide i - M 0 0 i + ∑ k ∈ range 31, ∑ j ∈ range (k+1),
    Family.w 46 K k j * family.h K k *
      ((K-1)*shift (k-j) (M (k+1) (j+1)) i - shift (k-j+1) (M (k+1) j) i)

theorem taylorU_eq (K r : ℝ) : taylorU K r = ∑ i ∈ range 1153, uCoeff K i*r^i := by
  have hz (f : ℕ → ℝ) : shift 0 f = f := by ext i; simp [shift]
  have hg : total r guide = C16.Gseries 46 1122 r := by
    have ht := total_shift r (by decide : 0 ≤ 31) (fun i => (C16.Gcoef (invDim 46) i : ℝ))
    rw [hz,pow_zero,one_mul] at ht
    exact ht
  have hm : total r (M 0 0) = series 46 0 0 1122 r := by
    simpa only [hz,pow_zero,one_mul] using total_M r (by decide : 0 ≤ 31) 0 0
  change taylorU K r = total r (uCoeff K)
  unfold taylorU uCoeff
  rw [total_add,total_sub,total_mul,hg,hm,total_sum,add_right_inj]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [total_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [total_mul,total_sub,total_mul,total_M r (by omega),total_M r (by omega),pow_succ]
  ring

/-- The coefficient comparison left by the value scan. -/
def ValueCharge : Prop := ∀ K ∈ Icc (6:ℝ) 7,
  (∑ i ∈ range 1153, |uCoeff K i-uTable.radialCoeff K i| * 2.33^i * (1+(i:ℝ)^2)) ≤ 2e-18

theorem value_fits (h : ValueCharge) : uTable.FitsJet taylorU :=
  uTable.fit_of_charge (n := 1153) (by decide +kernel) (by decide +kernel) taylorU_eq h

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
