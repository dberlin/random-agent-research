module

public import PowerContract
import Mathlib.Algebra.BigOperators.Field

/-! Two flag systems suffice on each comparison family. The same pair
of transports works for all its members, even when there are none. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset Module TwoFlags

variable {I F R Q : Type*} [Fintype I] [Field F] {X Z Y : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)] [∀ i, Fintype (Y i)]
  {s A B : ℝ} {ρ : I → ℝ} {T : R → (∀ i, X i) → F} {D : Q → (∀ i, Z i) → F}
  {a : ∀ i, Basis (X i) F (X i → F)} {w : ∀ i, X i → ℝ}
  {d : ∀ i, Basis (Z i) F (Z i → F)} {z : ∀ i, Z i → ℝ}
  {b : ∀ i, Basis (Y i) F (Y i → F)} {u v : ∀ i, Y i → ℝ}
  {L : ∀ i, (X i → F) →ₗ[F] (Y i → F)} {N : ∀ i, (Z i → F) →ₗ[F] (Y i → F)}

private theorem project_le (hs : 1 < s) (hr : ∀ i, 0 < ρ i)
    (hw : 0 ≤ w) (tr : Along L a w b u) : pathEnergy s ρ u ≤ pathEnergy s ρ w := by
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hr i).le
  apply ((tr i).sum_le (hw i) (fun t => t^s) (Real.zero_rpow (by linarith : s ≠ 0))
    (fun _ ht => Real.rpow_nonneg ht.le _)).trans
  exact sum_le_sum_of_subset_of_nonneg (fun j _ => mem_univ j)
    (fun j _ _ => Real.rpow_nonneg (hw i j) _)

private theorem weighted_gap (hu : pathEnergy s ρ u ≤ A) (hv : pathEnergy s ρ v ≤ A)
    (low : B ≤ pathEnergy s ρ (average u v)) :
    (∑ i, ∑ j, ρ i*gap s (u i j) (v i j)) ≤ A-B := by
  have eq (r x y : ℝ) : r*gap s x y = (r*x^s+r*y^s)/2-r*((x+y)/2)^s := by unfold gap; ring
  simp only [eq,sum_sub_distrib,← Finset.sum_div,sum_add_distrib]
  unfold pathEnergy at hu hv low
  unfold average at low
  linarith only [hu,hv,low]

/-- The comparison need only involve the core members. The enlarged
cover on the left is a *single* cover of the entire enlarged family. -/
theorem comparison_gap [Nonempty I] (hs : 1 < s) (hr : ∀ i, 0 < ρ i)
    (old : Simultaneous a T w) (ref : Simultaneous d D z) (f : Q → R)
    (common : ∀ q, act L (T (f q)) = act N (D q))
    (left : Along L a w b u) (right : Along N d z b v)
    (upper : pathEnergy s ρ w ≤ A) (reference : pathEnergy s ρ z ≤ A)
    (lower : B ≤ energy s ρ (fun q => act L (T (f q)))) :
    (∑ i, ∑ j, ρ i*gap s (u i j) (v i j)) ≤ A-B := by
  have mid : Simultaneous b (fun q => act L (T (f q))) (average u v) := by
    refine ⟨fun i j => div_nonneg (add_nonneg ((left i).nonneg j) ((right i).nonneg j)) zero_le_two,
      fun q => ?_⟩
    have hc := (ref.covers q).transport right
    rw [← common q] at hc
    have avg := ((old.covers (f q)).transport left).average hc
    rw [show ((1 : ℝ)+1)/2 = 1 by norm_num] at avg
    exact avg.2
  exact weighted_gap ((project_le hs hr old.1 left).trans upper)
    ((project_le hs hr ref.1 right).trans reference) (lower.trans (mid.energy_le hs hr))

/-- Charge each axis only to its own colour. -/
theorem diagonal_gap {K : Type*} [Fintype K] (c : I → K) (G : K → I → ℝ)
    (nn : ∀ k i, 0 ≤ G k i) (bound : ∀ k, (∑ i, G k i) ≤ A-B) :
    (∑ i, G (c i) i) ≤ Fintype.card K*(A-B) := by
  calc
    _ ≤ ∑ i, ∑ k, G k i := sum_le_sum fun i _ => single_le_sum (f:=fun k => G k i)
      (fun k _ => nn k i) (mem_univ _)
    _ = ∑ k, ∑ i, G k i := sum_comm
    _ ≤ ∑ _ : K, (A-B) := sum_le_sum fun k _ => bound k
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

#check comparison_gap
#print axioms comparison_gap
#check diagonal_gap
#print axioms diagonal_gap
end SliceCore.TensorTransport.Power
