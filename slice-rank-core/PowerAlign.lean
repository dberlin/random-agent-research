module

public import PowerOptAxis
public import PowerPathDeletion
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Feasible variations on an aligned family of actual coefficient tables.
The largest deficit is taken on the union of its supports; the family itself
need not be finite. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Module Finset TwoFlags Filter Topology

variable {I F R : Type*} [Fintype I] [Field F] {X : I → Type*} [∀ i, Fintype (X i)]
  {s t h : ℝ} {ρ : I → ℝ} {a : ∀ i, Basis (X i) F (X i → F)}
  {T : R → (∀ i, X i) → F} {w v : ∀ i, X i → ℝ}

/-- The edge witnessing a positive loss need not be chosen when the
competitor already has the same cost, including an empty support. -/
theorem Optimum.deficit (opt : Optimum s ρ T a w) (hv : 0 ≤ v) :
    ∃ h : ℝ, 0 ≤ h ∧ (∀ r, Covers a (T r) v (1-h)) ∧
      (pathEnergy s ρ v < pathEnergy s ρ w → 0 < h ∧
        ∃ e : ∀ i, X i, 1 ≤ ∑ i, w i (e i) ∧ ∑ i, v i (e i) ≤ 1-h) := by
  let E := univ.filter fun e => ∃ r, coeff a (T r) e ≠ 0
  let d := fun e : ∀ i, X i => 1 - ∑ i, v i (e i)
  let B := insert (0 : ℝ) (E.image d)
  obtain ⟨h,mem,max⟩ := B.exists_max_image id ⟨0,mem_insert_self ..⟩
  have nn : 0 ≤ h := max 0 (mem_insert_self ..)
  have cov (r : R) : Covers a (T r) v (1-h) := by
    refine ⟨hv,fun e he => ?_⟩
    have le : 1-(∑ i, v i (e i)) ≤ h := max (d e)
      (mem_insert_of_mem (mem_image_of_mem d (mem_filter.mpr ⟨mem_univ _,r,he⟩)))
    linarith only [le]
  refine ⟨h,nn,cov,fun loss => ?_⟩
  have pos : 0 < h := nn.lt_of_ne (by
    intro eq
    have all : Simultaneous a T v := ⟨hv,fun r e he => by simpa [← eq] using (cov r).2 e he⟩
    exact loss.not_ge (opt.minimal _ _ all))
  obtain ⟨e,he,eq⟩ := mem_image.mp ((mem_insert.mp mem).resolve_left pos.ne')
  obtain ⟨r,hr⟩ := (mem_filter.mp he).2
  exact ⟨pos,e,opt.cover.2 r e hr,by unfold d at eq; linarith only [eq]⟩

omit [∀ i, Fintype (X i)] in
theorem segment_feasible (hw : 0 ≤ w) (hv : 0 ≤ v) (ht : 0 ≤ t/h) (le : t/h ≤ 1) :
    0 ≤ segment w v h t ∧ ∀ e : ∀ i, X i,
      ∑ i, segment w v h t i (e i) = (1-t/h)*(∑ i, w i (e i)) + (t/h)*(∑ i, v i (e i)) := by
  have eq (i : I) (j : X i) : segment w v h t i j = (1-t/h)*w i j + (t/h)*v i j := by
    unfold segment; ring
  constructor
  · intro i j
    rw [eq]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr le) (hw i j)) (mul_nonneg ht (hv i j))
  · intro e
    simp only [eq,sum_add_distrib,Finset.mul_sum]

private theorem mean_point {x y : ℝ} (hs : 1 < s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let z := ((1-t)^s*x^s+(1-(1-t)^s)*y^s)^(1/s)
    (1-t)^s*x+(1-(1-t)^s)*y ≤ z ∧ (1-t)*x ≤ z := by
  let p := (1-t)^s
  have sp : 0 < s := by linarith
  have nn := sub_nonneg.mpr ht'
  have pp : 0 ≤ p := Real.rpow_nonneg nn _
  have qq : 0 ≤ 1-p := sub_nonneg.mpr (Real.rpow_le_one nn (by linarith) sp.le)
  have inv (u : ℝ) (hu : 0 ≤ u) : (u^s)^(1/s) = u := by
    rw [← Real.rpow_mul hu,mul_one_div_cancel sp.ne',Real.rpow_one]
  have bound (u : ℝ) (hu : 0 ≤ u) (h : u^s ≤ p*x^s+(1-p)*y^s) :
      u ≤ (p*x^s+(1-p)*y^s)^(1/s) :=
    (inv u hu).symm.le.trans (Real.rpow_le_rpow (Real.rpow_nonneg hu _) h (by positivity))
  constructor
  · refine bound (p*x+(1-p)*y) (by positivity) ?_
    exact (convexOn_rpow hs.le).2 hx hy pp qq (by ring)
  · refine bound ((1-t)*x) (by positivity) ?_
    rw [Real.mul_rpow nn hx]
    exact le_add_of_nonneg_right (mul_nonneg qq (Real.rpow_nonneg hy _))

omit [∀ i, Fintype (X i)] in
theorem mean_feasible (hs : 1 < s) (hw : 0 ≤ w) (hv : 0 ≤ v) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ powerMean s w v t ∧ ∀ e : ∀ i, X i, 1 ≤ ∑ i, w i (e i) →
      1-t ≤ ∑ i, powerMean s w v t i (e i) ∧
        (1 ≤ ∑ i, v i (e i) → 1 ≤ ∑ i, powerMean s w v t i (e i)) := by
  have nn := sub_nonneg.mpr ht'
  have point (i : I) (j : X i) := mean_point hs (hw i j) (hv i j) ht ht'
  refine ⟨fun i j => (mul_nonneg nn (hw i j)).trans (point i j).2,fun e he => ?_⟩
  constructor
  · refine (le_mul_of_one_le_right nn he).trans ?_
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => (point i (e i)).2
  · intro hy
    have pp := Real.rpow_nonneg nn s
    have qq := sub_nonneg.mpr (Real.rpow_le_one nn (by linarith) (show 0 ≤ s by linarith))
    have mix := add_le_add (le_mul_of_one_le_right pp he) (le_mul_of_one_le_right qq hy)
    rw [show (1-t)^s+(1-(1-t)^s) = 1 by ring,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib] at mix
    exact mix.trans (sum_le_sum fun i _ => (point i (e i)).1)

#check Optimum.deficit
#print axioms Optimum.deficit
#check segment_feasible
#print axioms segment_feasible
#check mean_feasible
#print axioms mean_feasible
end SliceCore.TensorTransport.Power
