module

public import ExteriorConePackedProduct

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
open Finset Polynomial
open Set (Icc)

abbrev Block := Ops.Data 53 223

/-- Keep actual support separate from the structural extent of the word. -/
def Supports (d : Block) (p : Plane) : Prop := Ops.Models d p ∧ Plane.Box p 53 36

def accumulate (d : ℕ → Block) : ℕ → Block
  | 0 => 0
  | n+1 => accumulate d n + d n

def fee (d : Block) (order : ℕ) : ℕ :=
  d.weightedCharge 36 (weight order 35) (weight order)

namespace Supports
variable {d e : Block} {p q : Plane}

lemma zero : Supports 0 0 := by
  refine ⟨Ops.Models.zero, ?_, fun k _ => ?_⟩
  · rw [natDegree_zero]; decide
  · rw [coeff_zero,natDegree_zero]; decide

lemma add (hp : Supports d p) (hq : Supports e q) : Supports (d+e) (p+q) := by
  refine ⟨hp.1.add hq.1, (natDegree_add_le p q).trans_lt (max_lt_iff.mpr ⟨hp.2.hy,hq.2.hy⟩),
    fun k hk => ?_⟩
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨hp.2.hx k hk,hq.2.hx k hk⟩)

lemma sub (hp : Supports d p) (hq : Supports e q) : Supports (d-e) (p-q) := by
  refine ⟨hp.1.sub hq.1, (natDegree_sub_le p q).trans_lt (max_lt_iff.mpr ⟨hp.2.hy,hq.2.hy⟩),
    fun k hk => ?_⟩
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans_lt (max_lt_iff.mpr ⟨hp.2.hx k hk,hq.2.hx k hk⟩)

lemma scale (hp : Supports d p) (b : ℤ) : Supports (d.scale b) ((b:Plane)*p) := by
  refine ⟨hp.1.scale b, natDegree_mul_le.trans_lt ?_, fun k hk => ?_⟩
  · rw [natDegree_intCast,zero_add]
    exact hp.2.hy
  · rw [coeff_intCast_mul]
    apply natDegree_mul_le.trans_lt
    rw [natDegree_intCast,zero_add]
    exact hp.2.hx k hk

lemma accumulate {n : ℕ} {d : ℕ → Block} {p : ℕ → Plane}
    (h : ∀ i < n, Supports (d i) (p i)) :
    Supports (Contraction.accumulate d n) (∑ i ∈ range n, p i) := by
  induction n with
  | zero => rw [sum_range_zero]; exact zero
  | succ n ih =>
    rw [sum_range_succ,Contraction.accumulate]
    exact (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).add (h n (Nat.lt_succ_self n))

lemma fee_le {u : ℂ} {a x : ℝ} (hp : Supports d p) (hu : ‖u‖ = 1) (order : ℕ)
    (ha : a ∈ Icc (-2.25:ℝ) 3.25) (hx : x ∈ Icc (-2.25:ℝ) 3.25) (hne : x ≠ a) :
    |atOrder order a x (spatial p u 26)| ≤ (fee d order:ℝ) :=
  atOrder_spatial_le hp.1 hp.2 hu 26 order ha hx hne

end Supports

lemma spatial_zero (u : ℂ) (center : ℕ) (z : ℝ) : spatial 0 u center z = 0 := by
  simp [spatial,chebSum,row]

lemma spatial_sum (n : ℕ) (p : ℕ → Plane) (u : ℂ) (center : ℕ) (z : ℝ) :
    spatial (∑ i ∈ range n, p i) u center z = ∑ i ∈ range n, spatial (p i) u center z := by
  induction n with
  | zero => rw [sum_range_zero,sum_range_zero,spatial_zero]
  | succ n ih => rw [sum_range_succ,sum_range_succ,spatial_add,ih]

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
