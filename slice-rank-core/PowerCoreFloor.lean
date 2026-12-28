module

public import PowerCore
import Mathlib.Algebra.BigOperators.Field

/-! A positive simultaneous cost pays for one supported tuple. In the
unweighted case this also pays for rounding the cap down. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset

variable {I F R : Type*} [Fintype I] [Nonempty I] [Field F] {X : I → Type*}
  [∀ i, Fintype (X i)] {s : ℝ} {ρ : I → ℝ}

private theorem point (hs : 1 < s) (v : I → ℝ) (nn : ∀ i, 0 ≤ v i) (he : 1 ≤ ∑ i, v i) :
    1 ≤ (Fintype.card I : ℝ)^(s-1)*(∑ i, (v i)^s) := by
  let k := (Fintype.card I : ℝ)
  have kp : 0 < k := by unfold k; positivity
  have eq : ∑ _ : I, 1/k = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_one_div_cancel kp.ne'
  have j := Real.rpow_arith_mean_le_arith_mean_rpow univ (fun _ : I => 1/k) v
    (fun _ _ => by positivity) eq (fun i _ => nn i) hs.le
  rw [← Finset.mul_sum,← Finset.mul_sum] at j
  have low := (Real.rpow_le_rpow (by positivity : 0 ≤ 1/k)
    (le_mul_of_one_le_right (by positivity) he) (by linarith : 0 ≤ s)).trans j
  rw [Real.div_rpow zero_le_one kp.le,Real.one_rpow,div_le_iff₀ (Real.rpow_pos_of_pos kp _)] at low
  refine low.trans_eq ?_
  change _ = k^(s-1)*_
  rw [Real.rpow_sub kp,Real.rpow_one]; ring

theorem energy_floor (hs : 1 < s) (hr : ∀ i, 1 ≤ ρ i) (T : R → (∀ i, X i) → F) (ne : T ≠ 0) :
    1 ≤ (Fintype.card I : ℝ)^(s-1)*energy s ρ T := by
  obtain ⟨a,w,h,_⟩ := exists_optimum hs (fun i => zero_le_one.trans (hr i)) T
  have support : ∃ r e, coeff a (T r) e ≠ 0 := by
    by_contra! bad
    apply ne
    funext r
    rw [← expand a (T r)]
    simp [bad]
  obtain ⟨r,e,he⟩ := support
  rw [h.energy_eq]
  refine (point hs (fun i => w i (e i)) (fun i => h.cover.1 i _) (h.cover.2 r e he)).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity))
  have nn (j : X i) := Real.rpow_nonneg (h.cover.1 i j) s
  exact (le_mul_of_one_le_left (nn _) (hr i)).trans
    (single_le_sum (f:=fun j => ρ i*(w i j)^s)
      (fun j _ => mul_nonneg (zero_le_one.trans (hr i)) (nn j)) (mem_univ _))

theorem energy_zero_iff (hs : 1 < s) (hr : ∀ i, 1 ≤ ρ i) (T : R → (∀ i, X i) → F) :
    energy s ρ T = 0 ↔ T = 0 := by
  refine ⟨fun hz => ?_,fun h => h.symm ▸ energy_zero hs (fun i => zero_lt_one.trans_le (hr i))⟩
  by_contra ne
  have bound := energy_floor hs hr T ne
  rw [hz,mul_zero] at bound
  exact one_ne_zero (le_antisymm bound zero_le_one)

omit [Nonempty I] in
theorem unit_scale (s : ℝ) : lossScale s (fun _ : I => 1) =
    s*(Fintype.card I : ℝ)^(s-1)/(2*(s-1)) := by simp [lossScale]

theorem scale_floor (hs : 1 < s) (hs' : s ≤ 2) (T : R → (∀ i, X i) → F)
    (hp : 0 < energy s (fun _ => 1) T) :
    1 ≤ lossScale s (fun _ : I => 1)*energy s (fun _ => 1) T := by
  have ne : T ≠ 0 := mt (energy_zero_iff hs (fun _ => le_rfl) T).mpr hp.ne'
  have low := energy_floor (ρ:=fun _ => 1) hs (fun _ => le_rfl) T ne
  rw [unit_scale,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 2*(s-1)),mul_assoc]
  exact (show 1*(2*(s-1)) ≤ s by linarith).trans (le_mul_of_one_le_right (by linarith) low)

omit [Nonempty I] in
theorem manuscript_scale {a : ℝ} (ha : 1 ≤ a) :
    lossScale (1+1/a) (fun _ : I => 1) = (a+1)*(Fintype.card I : ℝ)^(1/a)/2 := by
  have ap : 0 < a := by linarith
  rw [unit_scale,add_sub_cancel_left]
  field_simp

#check energy_floor
#print axioms energy_floor
#check energy_zero_iff
#print axioms energy_zero_iff
#check unit_scale
#print axioms unit_scale
#check scale_floor
#print axioms scale_floor
#check manuscript_scale
#print axioms manuscript_scale
end SliceCore.TensorTransport.Power
