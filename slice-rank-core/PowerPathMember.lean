module

public import PowerPathRate
import Mathlib.Algebra.BigOperators.Field

/-! The simultaneous bound uses the faster of two paths for each actual
member. Bases can be different for every pair. The premise is a scalar
bound on the average of actual path energies for small positive times. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Finset Filter Topology

variable {ι : Type*} {X : ι → Type*} [Fintype ι] [∀ i, Fintype (X i)]
variable {s h M : ℝ} {ρ : ι → ℝ} {w v : ∀ i, X i → ℝ}

/-- Prefer the mean path on ties. Use the constant path when there is
no positive loss, in particular when no constraint needs repairing. -/
def memberPath (s : ℝ) (ρ : ι → ℝ) (w v : ∀ i, X i → ℝ) (h t : ℝ) :=
  if pathEnergy s ρ v < pathEnergy s ρ w then
    if pathDrop s ρ w v/(s*h) ≤ pathEnergy s ρ w-pathEnergy s ρ v then powerMean s w v t
    else segment w v h t
  else w

private def rate (s : ℝ) (ρ : ι → ℝ) (w v : ∀ i, X i → ℝ) (h : ℝ) :=
  if pathEnergy s ρ v < pathEnergy s ρ w then
    max (pathEnergy s ρ w-pathEnergy s ρ v) (pathDrop s ρ w v/(s*h))
  else 0

private def line (s : ℝ) (ρ : ι → ℝ) (w v : ∀ i, X i → ℝ) (h t : ℝ) :=
  if pathEnergy s ρ v < pathEnergy s ρ w then
    if pathDrop s ρ w v/(s*h) ≤ pathEnergy s ρ w-pathEnergy s ρ v then
      meanLine s (pathEnergy s ρ w) (pathEnergy s ρ v) t
    else pathEnergy s ρ (segment w v h t)
  else pathEnergy s ρ w

private theorem line_spec (hs : 1 < s) (ρ : ι → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hv : ∀ i j, 0 ≤ v i j) (h : ℝ) :
    line s ρ w v h 0 = pathEnergy s ρ w ∧
    HasDerivAt (line s ρ w v h) (-(s*rate s ρ w v h)) 0 ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → line s ρ w v h t = pathEnergy s ρ (memberPath s ρ w v h t) := by
  by_cases pos : pathEnergy s ρ v < pathEnergy s ρ w
  · by_cases fast : pathDrop s ρ w v/(s*h) ≤ pathEnergy s ρ w-pathEnergy s ρ v
    · have eq : line s ρ w v h = meanLine s (pathEnergy s ρ w) (pathEnergy s ρ v) := by
        funext t; simp [line,pos,fast]
      rw [eq,rate,ite_eq_left pos,max_eq_left fast]
      refine ⟨by simp [meanLine],mean_deriv hs _ _,?_⟩
      intro t ht ht'
      rw [memberPath,ite_eq_left pos,ite_eq_left fast,mean_energy hs ρ hw hv ht ht']; rfl
    · have eq : line s ρ w v h = fun t => pathEnergy s ρ (segment w v h t) := by
        funext t; simp [line,pos,fast]
      rw [eq,rate,ite_eq_left pos,max_eq_right (le_of_not_ge fast)]
      refine ⟨by simp only [show segment w v h 0 = w by funext i j; simp [segment]],?_,
        fun t _ _ => by simp [memberPath,pos,fast]⟩
      have sp : 0 < s := by linarith
      rw [show s*(pathDrop s ρ w v/(s*h)) = pathDrop s ρ w v/h by
        rw [← div_div,← mul_div_assoc,mul_div_cancel₀ _ sp.ne']]
      exact segment_deriv hs _ _ _ _
  · have eq : line s ρ w v h = fun _ => pathEnergy s ρ w := by funext t; simp [line,pos]
    rw [eq,rate,ite_eq_right pos,mul_zero,neg_zero]
    exact ⟨rfl,hasDerivAt_const _ _,fun t _ _ => by simp [memberPath,pos]⟩

private theorem rate_ge (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ i, 0 < ρ i)
    (hw : ∀ i j, 0 ≤ w i j) (hv : ∀ i j, 0 ≤ v i j)
    (affected : pathEnergy s ρ v < pathEnergy s ρ w → 0 < h ∧
      ∃ e : ∀ i, X i, 1 ≤ ∑ i, w i (e i) ∧ ∑ i, v i (e i) ≤ 1-h) :
    max (pathEnergy s ρ w-pathEnergy s ρ v)
      (Real.sqrt ((pathEnergy s ρ w-pathEnergy s ρ v)/lossScale s ρ)) ≤ rate s ρ w v h := by
  rw [rate]
  split
  next hd =>
    obtain ⟨hp,e,cover,deficit⟩ := affected hd
    exact max_le_max le_rfl (rate_bound hs hs' hr hw hv hp hd e cover deficit).2
  next hd =>
    have hn := sub_nonpos.mpr (le_of_not_gt hd)
    exact max_le hn (Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hn
      (lossScale_nonneg hs hr))).le

private theorem average_rate {R : Type*} [Fintype R] [Nonempty R] (hs : 1 < s)
    (g : R → ℝ → ℝ) (r : R → ℝ) (base : ∀ j, g j 0 = M)
    (der : ∀ j, HasDerivAt (g j) (-(s*r j)) 0)
    (lower : ∀ᶠ t in 𝓝[>] (0 : ℝ), M*(1-t/(Fintype.card R : ℝ))^s ≤
      (∑ j, g j t)/(Fintype.card R : ℝ)) : ∑ j, r j ≤ M := by
  let n := (Fintype.card R : ℝ)
  have np : 0 < n := by unfold n; positivity
  have sp : 0 < s := by linarith
  have dx := ((hasDerivAt_id' (0 : ℝ)).div_const n).const_sub 1
  have dy := ((Real.hasDerivAt_rpow_const (x := 1-0/n) (p := s) (Or.inr hs.le)).comp 0 dx).const_mul M
  have dz := (HasDerivAt.fun_sum (u := univ) (fun j _ => der j)).div_const n
  have eq : M*(1-0/n)^s = (∑ j, g j 0)/n := by
    simp only [base,zero_div,sub_zero,Real.one_rpow,mul_one,sum_const,card_univ,nsmul_eq_mul]
    change M = n*M/n
    field_simp
  have cmp := germ_le dy dz eq lower
  simp only [zero_div,sub_zero,Real.one_rpow,mul_one,sum_neg_distrib,← Finset.mul_sum] at cmp
  field_simp at cmp
  exact neg_le_neg_iff.mp cmp

/-- A scalar lower bound for an average of feasible member paths suffices;
there is no fixed common adapted basis and no shared dual optimizer. -/
theorem member_sum {R : Type*} [Fintype R] [Nonempty R] (hs : 1 < s) (hs' : s ≤ 2)
    (hr : ∀ i, 0 < ρ i) (w v : R → ∀ i, X i → ℝ) (h : R → ℝ)
    (hw : ∀ r i j, 0 ≤ w r i j) (hv : ∀ r i j, 0 ≤ v r i j)
    (base : ∀ r, pathEnergy s ρ (w r) = M)
    (affected : ∀ r, pathEnergy s ρ (v r) < M → 0 < h r ∧
      ∃ e : ∀ i, X i, 1 ≤ ∑ i, w r i (e i) ∧ ∑ i, v r i (e i) ≤ 1-h r)
    (lower : ∀ᶠ t in 𝓝[>] (0 : ℝ), M*(1-t/(Fintype.card R : ℝ))^s ≤
      (∑ r, pathEnergy s ρ (memberPath s ρ (w r) (v r) (h r) t))/(Fintype.card R : ℝ)) :
    (∑ r, max (M-pathEnergy s ρ (v r)) (Real.sqrt ((M-pathEnergy s ρ (v r))/lossScale s ρ))) ≤ M := by
  have spec (r : R) := line_spec hs ρ (hw r) (hv r) (h r)
  apply le_trans _ (average_rate hs (fun r => line s ρ (w r) (v r) (h r))
    (fun r => rate s ρ (w r) (v r) (h r)) (fun r => (spec r).1.trans (base r))
    (fun r => (spec r).2.1) ?_)
  · refine sum_le_sum fun r _ => ?_
    rw [← base r]
    exact rate_ge hs hs' hr (hw r) (hv r) (by rw [base]; exact affected r)
  · filter_upwards [lower,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t le ht hi
    have ht' : 0 < t := ht
    have hi' : t < 1 := hi
    simpa only [fun r => (spec r).2.2 t ht'.le hi'.le] using le

#check member_sum
#print axioms member_sum
end SliceCore.TensorTransport.Power
