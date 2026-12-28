module

public import PowerCorePassive

/-! The alternative formulation in which the list itself is an axis.
Here the number of directions is already k+1; one must not count the list
again. The ceiling uses the manuscript upper bound on the weighted scale. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset

variable {I F R : Type*} [Fintype I] [Nonempty I] [Field F] {X : I → Type*}
  [∀ i, Fintype (X i)] {s ε : ℝ} {ρ : I → ℝ}

omit [Nonempty I] in
theorem weighted_scale_le (hs : 1 < s) (hr : ∀ i, 1 ≤ ρ i) :
    lossScale s ρ ≤ lossScale s (fun _ : I => 1) := by
  have sp : 0 < s-1 := by linarith
  unfold lossScale
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply Real.rpow_le_rpow _ _ sp.le
  · exact sum_nonneg fun i _ => Real.rpow_nonneg (zero_le_one.trans (hr i)) _
  · refine sum_le_sum fun i _ => ?_
    rw [Real.one_rpow]
    exact Real.rpow_le_one_of_one_le_of_nonpos (hr i) (div_nonpos_of_nonpos_of_nonneg (by norm_num) sp.le)

def AxesAt (s : ℝ) (ρ : I → ℝ) (T : R → (∀ i, X i) → F) (ε : ℝ) (b : ℕ) : Prop :=
  ∃ f : ∀ i, Fin (min b (Fintype.card (X i))) ↪ X i,
    (1-ε)*energy s ρ T ≤ energy s ρ (fun r (y : ∀ i, Fin (min b (Fintype.card (X i)))) => T r (fun i => f i (y i)))

theorem axes_at (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ i, 1 ≤ ρ i)
    (T : R → (∀ i, X i) → F) (he : 0 < ε) (he' : ε < 1) {b : ℕ}
    (zero : energy s ρ T = 0 → b = 0)
    (enough : 0 < energy s ρ T → 0 < b ∧
      lossScale s (fun _ : I => 1)*Fintype.card I*energy s ρ T*(1-ε)/ε ≤ b) : AxesAt s ρ T ε b := by
  have hr' (i : I) := zero_lt_one.trans_le (hr i)
  let L := lossScale s (fun _ : I => 1)
  let A := energy s ρ T
  let Y := fun i => Fin (min b (Fintype.card (X i)))
  rcases (energy_nonneg hs hr' T).eq_or_lt with eq | hp
  · have empty (i : I) : IsEmpty (Y i) := by
      have h := zero eq.symm
      unfold Y; rw [h,min_eq_left (Nat.zero_le _)]; infer_instance
    refine ⟨fun i => ⟨fun y => (empty i).false y |>.elim,fun y => (empty i).false y |>.elim⟩,?_⟩
    exact (show (1-ε)*A = 0 by unfold A; rw [← eq,mul_zero]).trans_le (energy_nonneg hs hr' _)
  obtain ⟨hb,cap⟩ := enough hp
  obtain ⟨f,pos,recip⟩ := axes_exact (Y:=Y) hs hs' hr' T hb hp (fun _ => Fintype.card_fin _)
  refine ⟨f,retain_of_budget hp pos hb he he' cap (recip.trans ?_)⟩
  apply add_le_add_right
  calc
    _ ≤ ∑ _ : I, L/b := sum_le_sum fun _ _ =>
      (sub_le_self _ (div_nonneg (lossScale_nonneg hs hr') (Nat.cast_nonneg _))).trans
        (div_le_div_of_nonneg_right (weighted_scale_le hs hr) (Nat.cast_nonneg _))
    _ = _ := by unfold L; rw [sum_const,card_univ,nsmul_eq_mul]; ring

theorem axes_ceiling (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ i, 1 ≤ ρ i)
    (T : R → (∀ i, X i) → F) (he : 0 < ε) (he' : ε < 1) :
    AxesAt s ρ T ε ⌈lossScale s (fun _ : I => 1)*Fintype.card I*energy s ρ T/ε⌉₊ := by
  apply axes_at hs hs' hr T he he' (fun z => by simp [z])
  intro hp
  have lp : 0 < lossScale s (fun _ : I => 1) := by
    have : 0 < s-1 := by linarith
    rw [unit_scale]; positivity
  refine ⟨Nat.ceil_pos.mpr (by positivity),le_trans ?_ (Nat.le_ceil _)⟩
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) (by linarith)) he.le

/-- Use `none` for the list axis and `some i` for active direction i.
An element of `X none` can be an arbitrary eligible passive tuple. -/
theorem weighted_list_core {K : Type*} [Fintype K] {X : Option K → Type*} [∀ i, Fintype (X i)]
    {a α : ℝ} (ha : 1 ≤ a) (hα : 0 < α) (hα' : α ≤ 1)
    (T : (∀ i, X i) → F) (he : 0 < ε) (he' : ε < 1) :
    let s := 1+1/a
    let ρ := fun i : Option K => if i = none then α⁻¹ else 1
    let A := energy s ρ (fun _ : Unit => T)
    let d := (Fintype.card K : ℝ)+1
    let b := ⌈(a+1)*d^(1/a)/2*d*A/ε⌉₊
    AxesAt s ρ (fun _ : Unit => T) ε b := by
  have ap : 0 < a := by linarith
  have sp : 1 < 1+1/a := lt_add_of_pos_right _ (one_div_pos.mpr ap)
  have le : 1+1/a ≤ 2 := by linarith only [(div_le_one ap).mpr ha]
  let r := fun i : Option K => if i = none then α⁻¹ else (1 : ℝ)
  have hr (i : Option K) : 1 ≤ r i := by
    unfold r; split
    · rw [← one_div]; exact (one_le_div hα).mpr hα'
    · exact le_rfl
  simpa only [manuscript_scale ha,Fintype.card_option,Nat.cast_add,Nat.cast_one] using
    axes_ceiling sp le hr (fun _ : Unit => T) he he'

/-- The explicit quadratic cap in the first part of Theorem 33, with
`g = t+1` trials for t passive axes. -/
theorem quadratic_list_core {K : Type*} [Fintype K] [Nonempty K] {X : Option K → Type*}
    [∀ i, Fintype (X i)] {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (T : (∀ i, X i) → F) (t : ℕ) :
    let ρ := fun i : Option K => if i = none then α⁻¹ else 1
    let A := energy 2 ρ (fun _ : Unit => T)
    let k := (Fintype.card K : ℝ)
    let ε := 1/(64*k*((t : ℝ)+1))
    let b := ⌈(k+1)^2*A/ε⌉₊
    AxesAt 2 ρ (fun _ : Unit => T) ε b := by
  let k := (Fintype.card K : ℝ)
  let ε := 1/(64*k*((t : ℝ)+1))
  have kp : 1 ≤ k := by unfold k; exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos)
  have ep : 0 < ε := by unfold ε; positivity
  have lt : ε < 1 := (div_lt_one (by positivity : 0 < 64*k*((t : ℝ)+1))).mpr
    ((show (1 : ℝ) < 64*k by linarith).trans_le
      (le_mul_of_one_le_right (by positivity) (by simp)))
  have h := weighted_list_core (a:=1) le_rfl hα hα' T ep lt
  simpa only [div_one,Real.rpow_one,show (1 : ℝ)+1 = 2 by norm_num,
      show ∀ z : ℝ, 2*z/2 = z by intro z; ring,sq] using h

#check quadratic_list_core
#print axioms quadratic_list_core
#check weighted_scale_le
#print axioms weighted_scale_le
#check axes_at
#print axioms axes_at
#check axes_ceiling
#print axioms axes_ceiling
#check weighted_list_core
#print axioms weighted_list_core
end SliceCore.TensorTransport.Power
