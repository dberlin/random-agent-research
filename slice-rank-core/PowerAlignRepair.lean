module

public import PowerAlign

/-! On a common basis the extended competitor covers all tuples avoiding
the erased basis position. Both corrected paths give actual unit covers. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Module Finset Filter Topology

variable {I F R : Type*} [Fintype I] [Field F] {X : I → Type*} [∀ i, Fintype (X i)]
  {s t h : ℝ} {ρ : I → ℝ} {a : ∀ i, Basis (X i) F (X i → F)}
  {T : R → (∀ i, X i) → F} {w v : ∀ i, X i → ℝ}

private theorem repair_cover (i : I) (j : X i) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (low : ∀ r e, coeff a (T r) e ≠ 0 → 1-t ≤ ∑ k, w k (e k))
    (high : ∀ r e, coeff a (T r) e ≠ 0 → e i ≠ j → 1 ≤ ∑ k, w k (e k)) :
    Simultaneous a T (repair w i j (w i j+t)) := by
  let z := repair w i j (w i j+t)
  have diff (e : ∀ k, X k) : (∑ k, z k (e k)) - (∑ k, w k (e k)) = if e i = j then t else 0 := by
    rw [← sum_sub_distrib,Fintype.sum_eq_single i (fun k hk => by simp [z,repair,hk])]
    by_cases eq : e i = j <;> simp [z,repair,eq]
  constructor
  · intro k x
    by_cases eq : k = i
    · subst k
      by_cases hx : x = j
      · subst x; simpa [repair] using add_nonneg (hw i j) ht
      · simpa [repair,hx] using hw i x
    · simpa [repair,eq] using hw k x
  · intro r e he
    have p := diff e
    change 1 ≤ ∑ k, z k (e k)
    split at p
    next => linarith only [p,low r e he]
    next hj => linarith only [p,high r e he hj]

theorem repaired_paths (hs : 1 < s) (hc : Simultaneous a T w) (hv : 0 ≤ v)
    (i : I) (x : X i) (zero : v i x = 0) (hh : 0 ≤ h) (low : ∀ r, Covers a (T r) v (1-h))
    (high : ∀ r e, coeff a (T r) e ≠ 0 → e i ≠ x → 1 ≤ ∑ k, v k (e k))
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Simultaneous a T (repairSegment w v i x h t) ∧ Simultaneous a T (repairMean s w v i x t) := by
  obtain ⟨nn,eq⟩ := segment_feasible (t:=t) (h:=1) hc.1 hv (by simpa using ht) (by simpa using ht')
  obtain ⟨np,mean⟩ := mean_feasible hs hc.1 hv ht ht'
  have seg : segment w v 1 t i x = (1-t)*w i x := by rw [segment,zero]; ring
  have mul : powerMean s w v t i x = (1-t)*w i x := by
    have sp : 0 < s := by linarith
    have one := sub_nonneg.mpr ht'
    rw [powerMean,zero,Real.zero_rpow sp.ne',mul_zero,add_zero,← Real.mul_rpow one (hc.1 i x),
      ← Real.rpow_mul (mul_nonneg one (hc.1 i x)),mul_one_div_cancel sp.ne',Real.rpow_one]
  constructor
  · rw [repairSegment,← seg]
    apply repair_cover i x nn (mul_nonneg ht hh)
    · intro r e he
      rw [eq,div_one]
      linarith only [add_le_add (mul_le_mul_of_nonneg_left (hc.2 r e he) (sub_nonneg.mpr ht'))
        (mul_le_mul_of_nonneg_left ((low r).2 e he) ht)]
    · intro r e he ne
      rw [eq,div_one]
      linarith only [add_le_add (mul_le_mul_of_nonneg_left (hc.2 r e he) (sub_nonneg.mpr ht'))
        (mul_le_mul_of_nonneg_left (high r e he ne) ht)]
  · rw [repairMean,← mul]
    exact repair_cover i x np ht (fun r e he => (mean e (hc.2 r e he)).1)
      (fun r e he ne => (mean e (hc.2 r e he)).2 (high r e he ne))

/-- Comparison with any nonnegative zero extension, in aligned coordinates.
The loss estimate itself requires neither optimizer nor feasibility premises
on the smaller table beyond coverage of the surviving coefficients. -/
theorem Optimum.aligned_loss (opt : Optimum s ρ T a w) (hs : 1 < s) (hs' : s ≤ 2)
    (hr : ∀ k, 0 < ρ k) (hv : 0 ≤ v) (i : I) (x : X i) (zero : v i x = 0)
    (high : ∀ r e, coeff a (T r) e ≠ 0 → e i ≠ x → 1 ≤ ∑ k, v k (e k)) :
    let p := ρ i*(w i x)^(s-1)
    pathEnergy s ρ w - pathEnergy s ρ v ≤ min p (lossScale s ρ*p^2) := by
  obtain ⟨h,hh,low,affected⟩ := opt.deficit hv
  have both : ∀ᶠ t in 𝓝[>] (0 : ℝ), Simultaneous a T (repairSegment w v i x h t) ∧
      Simultaneous a T (repairMean s w v i x t) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht hi
    exact repaired_paths hs opt.cover hv i x zero hh low high (show 0 < t from ht).le (show t < 1 from hi).le
  exact coordinate_loss hs hs' hr opt.cover.1 hv i x zero affected
    (both.mono fun _ p => opt.minimal _ _ p.1) (both.mono fun _ p => opt.minimal _ _ p.2)

#check repaired_paths
#print axioms repaired_paths
#check Optimum.aligned_loss
#print axioms Optimum.aligned_loss
end SliceCore.TensorTransport.Power
