module

public import PowerPathRate
import Mathlib.Algebra.BigOperators.Field

/-! The two explicit coordinate repairs and their energy derivatives.
The erased entry of the reoptimized array is extended by zero. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Finset Filter Topology

variable {ι : Type*} {X : ι → Type*} [Fintype ι] [∀ i, Fintype (X i)]
variable {s h : ℝ} {ρ : ι → ℝ} {w v : ∀ i, X i → ℝ}

def repair (w : ∀ i, X i → ℝ) (i : ι) (j : X i) (z : ℝ) : ∀ i, X i → ℝ := by
  classical
  exact Function.update w i (Function.update (w i) j z)

private theorem updated_sum {A : Type*} [Fintype A] (f g : A → ℝ) (a : A)
    (same : ∀ b, b ≠ a → g b = f b) : ∑ b, g b = ∑ b, f b + (g a-f a) := by
  classical
  have eq : ∑ b ∈ univ.erase a, g b = ∑ b ∈ univ.erase a, f b :=
    sum_congr rfl fun b hb => same b (mem_erase.mp hb).1
  rw [← sum_erase_add _ g (mem_univ a),← sum_erase_add _ f (mem_univ a),eq]
  ring

theorem repair_energy (s : ℝ) (ρ : ι → ℝ) (w : ∀ i, X i → ℝ) (i : ι) (j : X i) (z : ℝ) :
    pathEnergy s ρ (repair w i j z) = pathEnergy s ρ w + ρ i*(z^s-(w i j)^s) := by
  classical
  have one := updated_sum (fun a => ∑ b, ρ a * (w a b)^s)
    (fun a => ∑ b, ρ a * (repair w i j z a b)^s) i (by
      intro a ha; simp [repair,Function.update_of_ne ha])
  have two := updated_sum (fun b => ρ i * (w i b)^s) (fun b => ρ i * (repair w i j z i b)^s) j (by
    intro b hb; simp [repair,Function.update_of_ne hb])
  unfold pathEnergy
  rw [one,two]
  simp [repair,mul_sub]

def repairSegment (w v : ∀ i, X i → ℝ) (i : ι) (j : X i) (h t : ℝ) :=
  repair (segment w v 1 t) i j ((1-t)*w i j+t*h)

def repairMean (s : ℝ) (w v : ∀ i, X i → ℝ) (i : ι) (j : X i) (t : ℝ) :=
  repair (powerMean s w v t) i j ((1-t)*w i j+t)

private def correction (s ρ x h t : ℝ) := ρ * (((1-t)*x+t*h)^s-((1-t)*x)^s)

private theorem correction_deriv (hs : 1 < s) (ρ x h : ℝ) :
    HasDerivAt (correction s ρ x h) (s*h*(ρ*x^(s-1))) 0 := by
  have a := ((hasDerivAt_id' (0 : ℝ)).const_sub 1).mul_const x
  have b := a.add ((hasDerivAt_id' (0 : ℝ)).mul_const h)
  have da := (Real.hasDerivAt_rpow_const (x := (1-0)*x) (p := s) (Or.inr hs.le)).comp 0 a
  have db := (Real.hasDerivAt_rpow_const (x := (1-0)*x+0*h) (p := s) (Or.inr hs.le)).comp 0 b
  convert (db.sub da).const_mul ρ using 1 <;> try rfl
  simp only [sub_zero,one_mul,zero_mul,add_zero]; ring

/-- The directional inequality for the segment to the deleted optimum
with the lost coordinate increased by h. -/
theorem coordinate_direction (hs : 1 < s) (ρ : ι → ℝ) (i : ι) (j : X i)
    (zero : v i j = 0)
    (lower : ∀ᶠ t in 𝓝[>] (0 : ℝ), pathEnergy s ρ w ≤ pathEnergy s ρ (repairSegment w v i j h t)) :
    pathDrop s ρ w v ≤ s*h*(ρ i*(w i j)^(s-1)) := by
  have d := (segment_deriv hs ρ w v 1).add (correction_deriv hs (ρ i) (w i j) h)
  have le := germ_le (hasDerivAt_const (0 : ℝ) (pathEnergy s ρ w)) d
    (by simp [show segment w v 1 0 = w by funext a b; simp [segment],correction]) (by
      filter_upwards [lower] with t ht
      rw [repairSegment,repair_energy,show segment w v 1 t i j = (1-t)*w i j by
        rw [segment,zero]; ring] at ht
      exact ht)
  rw [div_one] at le
  linarith only [le]

/-- The power mean repair gives linear retention even at a small side. -/
theorem coordinate_linear (hs : 1 < s) (ρ : ι → ℝ) (i : ι) (j : X i)
    (hw : ∀ a b, 0 ≤ w a b) (hv : ∀ a b, 0 ≤ v a b) (zero : v i j = 0)
    (lower : ∀ᶠ t in 𝓝[>] (0 : ℝ), pathEnergy s ρ w ≤ pathEnergy s ρ (repairMean s w v i j t)) :
    pathEnergy s ρ w-pathEnergy s ρ v ≤ ρ i*(w i j)^(s-1) := by
  have sp : 0 < s := by linarith
  have d := (mean_deriv hs (pathEnergy s ρ w) (pathEnergy s ρ v)).add
    (correction_deriv hs (ρ i) (w i j) 1)
  have le := germ_le (hasDerivAt_const (0 : ℝ) (pathEnergy s ρ w)) d
    (by simp [meanLine,correction]) (by
      filter_upwards [lower,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht h0 h1
      have h0' : 0 < t := h0
      have h1' : t < 1 := h1
      have z : powerMean s w v t i j = (1-t)*w i j := by
        have nn := sub_nonneg.mpr h1'.le
        rw [powerMean,zero,Real.zero_rpow sp.ne',mul_zero,add_zero,← Real.mul_rpow nn (hw i j),
          ← Real.rpow_mul (mul_nonneg nn (hw i j)),mul_one_div_cancel sp.ne',Real.rpow_one]
      rw [repairMean,repair_energy,z,mean_energy hs ρ hw hv h0'.le h1'.le] at ht
      simpa only [Pi.add_apply,meanLine,correction,mul_one] using ht)
  apply le_of_mul_le_mul_left _ sp
  linarith only [le]

/-- No edge or positive deficit is assumed when there is no loss. -/
theorem coordinate_loss (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ i, 0 < ρ i)
    (hw : ∀ a b, 0 ≤ w a b) (hv : ∀ a b, 0 ≤ v a b)
    (i : ι) (j : X i) (zero : v i j = 0)
    (affected : pathEnergy s ρ v < pathEnergy s ρ w → 0 < h ∧
      ∃ e : ∀ a, X a, 1 ≤ ∑ a, w a (e a) ∧ ∑ a, v a (e a) ≤ 1-h)
    (linear : ∀ᶠ t in 𝓝[>] (0 : ℝ), pathEnergy s ρ w ≤ pathEnergy s ρ (repairSegment w v i j h t))
    (mean : ∀ᶠ t in 𝓝[>] (0 : ℝ), pathEnergy s ρ w ≤ pathEnergy s ρ (repairMean s w v i j t)) :
    let p := ρ i*(w i j)^(s-1)
    pathEnergy s ρ w-pathEnergy s ρ v ≤ min p (lossScale s ρ*p^2) := by
  refine le_min (coordinate_linear hs ρ i j hw hv zero mean) ?_
  by_cases pos : pathEnergy s ρ v < pathEnergy s ρ w
  · obtain ⟨hp,e,cover,deficit⟩ := affected pos
    obtain ⟨hl,rate⟩ := rate_bound hs hs' hr hw hv hp pos e cover deficit
    have dir := coordinate_direction hs ρ i j zero linear
    have cmp := rate.trans ((div_le_iff₀ (show 0 < s*h by positivity)).mpr
      (dir.trans_eq (mul_comm _ _)))
    rw [mul_comm (lossScale s ρ),← div_le_iff₀ hl]
    exact (Real.sqrt_le_iff.mp cmp).2
  · exact (sub_nonpos.mpr (le_of_not_gt pos)).trans (mul_nonneg (lossScale_nonneg hs hr) (sq_nonneg _))

#check repair_energy
#print axioms repair_energy
#check coordinate_direction
#print axioms coordinate_direction
#check coordinate_linear
#print axioms coordinate_linear
#check coordinate_loss
#print axioms coordinate_loss
end SliceCore.TensorTransport.Power
