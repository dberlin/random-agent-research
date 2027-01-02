module

public import AngularRootCell
import all AngularRootCell

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Exterior.Diagonal Finset Set
open SphericalCovering.AxisPolynomial SphericalCovering.AxisPolynomial.P

private def hull (k : ℕ) (f : ℕ → ℤ) (l u : ℤ) :=
  let p := c 1000 * hom k f
  (p - c (l*scale) * total k).ok && (c (u*scale) * total k - p).ok

private def raw (a : List ℤ) (i : ℕ) := a[i]?.getD 0
private def slopeRow (a : List ℤ) (i : ℕ) := ((i:ℤ)+1)*raw a (i+1)

private lemma enclosure {k : ℕ} {f : ℕ → ℤ} {l u : ℤ} (h : hull k f l u)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    value k (fun i => (f i:ℝ)/scale) x ∈ Icc ((l:ℝ)/1000) ((u:ℝ)/1000) := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp h
  have a := P.nonneg _ ha hx.1 (sub_nonneg.mpr hx.2)
  have b := P.nonneg _ hb hx.1 (sub_nonneg.mpr hx.2)
  simp only [eval_sub,eval_mul,eval_c,hom_eq,total_eq,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] at a b
  have hs : (0:ℝ) < scale := by norm_num [scale]
  constructor <;> apply le_of_mul_le_mul_left _ hs <;> linarith only [a,b]

private lemma derivative (a : List ℤ) (x : ℝ) :
    deriv (value 30 (coefficients a)) x = value 29 (fun i => (slopeRow a i:ℝ)/scale) x := by
  have hd : HasDerivAt (value 30 (coefficients a))
      (∑ i ∈ range 31, coefficients a i * ((i:ℝ)*x^(i-1))) x := by
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pow i x).const_mul _
  rw [hd.deriv,sum_range_succ' (n := 30),value]
  simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero]
  apply sum_congr rfl
  intro i _
  simp only [coefficients,slopeRow,raw,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,
    Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  ring

set_option maxHeartbeats 12000000 in
private theorem ranges :
    hull 30 (raw hRow) 434 4175 ∧ hull 30 (raw cRow) (-176) 1051 ∧ hull 30 (raw bRow) (-375) 954 ∧
    hull 29 (slopeRow hRow) 637 16629 ∧ hull 29 (slopeRow cRow) 26 9823 := by decide +kernel

/-- The signed ranges hold on the full projected unit interval. In
particular both fields are increasing there, including at either endpoint. -/
theorem field_bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    value 30 proposal.H x ∈ Icc (0.434:ℝ) 4.175 ∧
    value 30 proposal.C x ∈ Icc (-0.176:ℝ) 1.051 ∧
    value 30 proposal.B x ∈ Icc (-0.375:ℝ) 0.954 ∧
    deriv (value 30 proposal.H) x ∈ Icc (0.637:ℝ) 16.629 ∧
    deriv (value 30 proposal.C) x ∈ Icc (0.026:ℝ) 9.823 := by
  obtain ⟨hh,hc,hb,hd,he⟩ := ranges
  have d := enclosure hd hx
  have e := enclosure he hx
  rw [← derivative] at d e
  have h := enclosure hh hx
  have c := enclosure hc hx
  have b := enclosure hb hx
  norm_num at h c b d e ⊢
  exact ⟨h,c,b,d,e⟩

end SphericalCovering.AngularLoss.AngularRoot.Cell
