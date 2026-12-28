module

public import PowerColourPatch

/-! Each axis uses its own marginal identity. Thus the pivot charge has
no colour factor, even when the reference boxes overlap. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset Module Submodule TwoFlags PivotSchedule

variable {I K F : Type*} [Fintype I] [Field F] {X : I → Type*} {s A : ℝ}
  {C D : ∀ i, Finset (X i)}

def pivotFactor (s : ℝ) (n : ℕ) := (n : ℝ)/(threshold s n)^(s-1)

private theorem high_dimension {J Y : Type*} [Fintype J] [Fintype Y]
    (b : Basis J F (J → F)) (w : J → ℝ) (L : (J → F) →ₗ[F] (Y → F))
    (hs : 1 < s) (nn : ∀ j, 0 ≤ w j) {h : ℝ} (hh : 0 < h)
    (sum : (∑ j, (w j)^(s-1)) ≤ A) :
    (finrank F ((levelSpan F b w h).map L) : ℝ) ≤ A/h^(s-1) := by
  let S := univ.filter fun j => h ≤ w j
  have count : finrank F ((levelSpan F b w h).map L) ≤ S.card := by
    rw [map_levelSpan,levelSpan,← Set.range_domRestrict]
    exact (finrank_range_le_card _).trans (Fintype.card_subtype (fun j => h ≤ w j)).le
  refine (Nat.cast_le.mpr count).trans ((le_div_iff₀ (Real.rpow_pos_of_pos hh _)).mpr ?_)
  calc
    _ = ∑ _ ∈ S, h^(s-1) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ j ∈ S, (w j)^(s-1) := sum_le_sum fun j hj =>
      Real.rpow_le_rpow hh.le (mem_filter.mp hj).2 (by linarith)
    _ ≤ ∑ j, (w j)^(s-1) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => Real.rpow_nonneg (nn j) _)
    _ ≤ A := sum

theorem high_count (hs : 1 < s) (c : I → K) (T : (∀ i, X i) → F)
    (d : ∀ k i, Basis (↥(patch c C D k i)) F (↥(patch c C D k i) → F))
    (z : ∀ k i, patch c C D k i → ℝ)
    (opt : ∀ k, Optimum s (fun _ => 1) (box T (patch c C D k)) (d k) (z k))
    (price : ∀ k, boxEnergy s T (patch c C D k) ≤ A) (i : I) :
    (finrank F (high s c C D d z i) : ℝ) ≤ A/(threshold s (Fintype.card I))^(s-1) := by
  let : Nonempty I := ⟨i⟩
  have marg := (opt (c i)).axis_sum hs i
  simp only [one_mul] at marg
  exact high_dimension (d (c i) i) (z (c i) i) (LinearMap.funLeft F F (own c C D i))
    hs ((opt (c i)).cover.1 i) (div_pos (allowance_pos hs) (by positivity))
    (marg.trans_le ((opt (c i)).energy_eq.symm.trans_le (price (c i))))

theorem high_total (hs : 1 < s) (c : I → K) (T : (∀ i, X i) → F)
    (d : ∀ k i, Basis (↥(patch c C D k i)) F (↥(patch c C D k i) → F))
    (z : ∀ k i, patch c C D k i → ℝ)
    (opt : ∀ k, Optimum s (fun _ => 1) (box T (patch c C D k)) (d k) (z k))
    (price : ∀ k, boxEnergy s T (patch c C D k) ≤ A) :
    ((∑ i, finrank F (high s c C D d z i) : ℕ) : ℝ) ≤ pivotFactor s (Fintype.card I)*A := by
  rw [Nat.cast_sum]
  refine (sum_le_sum fun i _ => high_count hs c T d z opt price i).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,pivotFactor]; ring

theorem allowance_quarter (hs : 1 < s) : 1/4 ≤ allowance s := by
  have p := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-s/2)
  have sq : ((2 : ℝ)^(-s/2))^2 ≤ 1/2 := by
    rw [← Real.rpow_two,← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  unfold allowance
  nlinarith only [sq,p]

theorem pivotFactor_le (hs : 1 < s) {n : ℕ} (hn : 0 < n) :
    pivotFactor s n ≤ (4*n : ℝ)^s := by
  have np : 0 < (n : ℝ) := by positivity
  have tp : 0 < threshold s n := div_pos (allowance_pos hs) np
  have le : (1 : ℝ)/(4*n) ≤ threshold s n := by
    rw [threshold,← div_div]
    exact div_le_div_of_nonneg_right (allowance_quarter hs) np.le
  rw [pivotFactor,div_eq_mul_inv,← Real.inv_rpow tp.le]
  have inv : (threshold s n)⁻¹ ≤ 4*n := by
    rw [← one_div,div_le_iff₀ tp,mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (4*n : ℝ))).mp le
  refine (mul_le_mul (by linarith : (n : ℝ) ≤ 4*n)
    (Real.rpow_le_rpow (inv_nonneg.mpr tp.le) inv (by linarith : 0 ≤ s-1))
    (by positivity) (by positivity)).trans_eq ?_
  rw [Real.rpow_sub (by positivity : (0 : ℝ) < 4*n),Real.rpow_one,mul_div_cancel₀ _ (by positivity)]

theorem pivotFactor_two (n : ℕ) : pivotFactor 2 n = 2*(n : ℝ)^2 := by
  cases n with
  | zero => simp [pivotFactor]
  | succ n =>
    rw [pivotFactor,threshold,allowance,show (-(2 : ℝ))/2 = -1 by norm_num,Real.rpow_neg_one,
      show (2 : ℝ)-1 = 1 by norm_num,Real.rpow_one]
    field_simp; ring

#check high_count
#print axioms high_count
#check high_total
#print axioms high_total
#check allowance_quarter
#print axioms allowance_quarter
#check pivotFactor_le
#print axioms pivotFactor_le
#check pivotFactor_two
#print axioms pivotFactor_two
end SliceCore.TensorTransport.Power
