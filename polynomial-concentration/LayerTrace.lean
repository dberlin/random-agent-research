module

public import LayerKernel

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge TransportPin
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {m r : ℕ}

theorem bin_step (n r : ℕ) (h : r < n) :
    (n.choose r:ℝ) * ((n:ℝ)-r) = (n.choose (r+1):ℝ) * ((r:ℝ)+1) := by
  rw [← Nat.cast_sub h.le]
  exact_mod_cast (Nat.choose_succ_right_eq n r).symm

private theorem square_hom (I : Type*) [Fintype I] [DecidableEq I] (r : ℕ) :
    (𝔼 x, (homogeneous I r x)^2) = ((Fintype.card I).choose r:ℝ) := by
  simpa only [sq,ite_true] using orthog I r r

private theorem tilt_hom (I : Type*) [Fintype I] [DecidableEq I] (r : ℕ) :
    (((r:ℝ)+1)^2 * (Fintype.card I).choose (r+1)) ≤
      𝔼 x, signs x ^ 2 * (homogeneous I r x)^2 := by
  have he (x : Cube I) : signs x ^ 2 * homogeneous I r x ^ 2 =
      ((r:ℝ)+1)^2 * homogeneous I (r+1) x ^ 2 +
      (if r = 0 then 0 else (2*((r:ℝ)+1)*(↑(Fintype.card I-(r-1)):ℝ)) *
        (homogeneous I (r+1) x * homogeneous I (r-1) x) +
        (↑(Fintype.card I-(r-1)):ℝ)^2 * homogeneous I (r-1) x ^ 2) := by
    rw [← mul_pow,radial_recurrence,Nat.cast_add,Nat.cast_one]
    split <;> ring
  simp only [he,expect_add_distrib,← mul_expect,square_hom]
  refine le_add_of_nonneg_right ?_
  by_cases hr : r = 0
  · simp [hr]
  simp only [ite_eq_right hr,expect_add_distrib,← mul_expect,orthog,ite_eq_right (by omega : r+1 ≠ r-1),
    mul_zero,zero_add,square_hom]
  positivity

theorem kernel_trace (hm : m ≤ Fintype.card I) :
    (𝔼 y : Cube I, 𝔼 x, (kernel m x y)^2) ≤ (m:ℝ)^3 := by
  simp only [kernel,diagonal,expect_sum_comm]
  refine (sum_le_sum (g := fun _ => (m:ℝ)^2) ?_).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul]; ring)
  intro r hr
  have hr' := mem_range.mp hr
  have hp : (0:ℝ) < (Fintype.card I).choose r := by exact_mod_cast Nat.choose_pos (hr'.le.trans hm)
  rw [← expect_mul]
  simp only [mul_pow,← mul_expect,square_hom]
  have h : (r:ℝ) ≤ m := by exact_mod_cast hr'.le
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

theorem kernel_tilt (hm : 8*m ≤ Fintype.card I) :
    (m:ℝ)^4 * Fintype.card I ≤ 𝔼 y : Cube I, (signs y)^2 * (𝔼 x, kernel (4*m) x y ^ 2) := by
  let n := Fintype.card I
  have he (r) (hr : r ∈ Ico m (2*m)) :
      (m:ℝ)^3 * n ≤ (𝔼 y, signs y ^ 2 *
        ((((↑(4*m:ℕ):ℝ) - r) / n.choose r * homogeneous I r y)^2 * n.choose r)) := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hr
    have hn : r < n := by unfold n; omega
    have hp : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hn.le
    let c := (4*(m:ℝ)-r) / n.choose r
    have h₀ (y : Cube I) : (signs y)^2 * ((((↑(4*m:ℕ):ℝ) - r) / n.choose r * homogeneous I r y)^2 * n.choose r) =
        (c^2*n.choose r) * (signs y ^ 2 * homogeneous I r y ^ 2) := by unfold c; push_cast; ring
    simp only [h₀,← mul_expect]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tilt_hom I r) (by positivity : 0 ≤ c^2 * n.choose r))
    have h₁' : (m:ℝ) ≤ r := by exact_mod_cast h₁
    have h₂' : (r:ℝ) < 2*m := by exact_mod_cast h₂
    have hn' : 8*(m:ℝ) ≤ n := by exact_mod_cast hm
    calc
      _ ≤ (2*(m:ℝ))^2 * m * ((n:ℝ)/2) := by nlinarith [show 0 ≤ (m:ℝ)^3*n by positivity]
      _ ≤ (4*(m:ℝ)-r)^2 * (r+1:ℝ) * ((n:ℝ)-r) := by
        exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) (by linarith)
          (by positivity) (sq_nonneg _)) (by linarith) (by positivity) (by positivity)
      _ = _ := by
        change _ = c^2 * (n.choose r:ℝ) * (((r:ℝ)+1)^2 * n.choose (r+1))
        unfold c
        field_simp
        linear_combination (4*(m:ℝ)-r)^2 * bin_step n r hn
  simp only [kernel,diagonal,mul_sum,expect_sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Ico m (2*m)) ?_ ?_)
  · refine le_trans ?_ (sum_le_sum he)
    rw [sum_const,Nat.card_Ico,show 2*m-m=m by omega,nsmul_eq_mul]
    unfold n; exact le_of_eq (by ring)
  · intro r hr; exact mem_range.mpr (by have := mem_Ico.mp hr; omega)
  exact fun _ _ _ => expect_nonneg fun _ _ => by positivity

theorem up_trace (hm : m ≤ Fintype.card I) :
    (𝔼 y : Cube I, 𝔼 x, (up m x y)^2) ≤ (m:ℝ)^2 * Fintype.card I := by
  simp only [up,diagonal,expect_sum_comm]
  refine (sum_le_sum (g := fun _ => (m:ℝ)*Fintype.card I) ?_).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul]; ring)
  intro r hr
  have hr' := mem_range.mp hr
  have hn := hr'.trans_le hm
  have hp : (0:ℝ) < (Fintype.card I).choose r := by exact_mod_cast Nat.choose_pos hn.le
  rw [← expect_mul]
  simp only [mul_pow,← mul_expect,square_hom]
  have h : (r:ℝ)+1 ≤ m := by exact_mod_cast hr'
  refine le_trans (b := ((r:ℝ)+1)*((Fintype.card I:ℝ)-r)) ?_
    (mul_le_mul h (sub_le_self _ (by positivity)) (by exact sub_nonneg.mpr (Nat.cast_le.mpr hn.le)) (by positivity))
  apply le_of_eq
  field_simp
  linear_combination -bin_step _ _ hn

/-- Squared displacement of the tapered kernel costs two fewer powers of
    the degree than the typical squared position. -/
theorem delta_trace (hm : m ≤ Fintype.card I) :
    (𝔼 y : Cube I, 𝔼 x, ((signs y-signs x)*kernel m x y)^2) ≤ 4 * (m:ℝ)^2 * Fintype.card I := by
  have he (x y : Cube I) : ((signs y-signs x)*kernel m x y)^2 ≤ 2*(up m x y)^2 + 2*(up m y x)^2 := by
    rw [kernel_diff x y hm]; linarith only [sq_nonneg (up m x y + up m y x)]
  have h := expect_le_expect (s := univ) fun y _ => expect_le_expect (s := univ) fun x _ => he x y
  simp only [expect_add_distrib,← mul_expect] at h
  have hr : (𝔼 x : Cube I, 𝔼 y, (up m x y)^2) ≤ (m:ℝ)^2 * Fintype.card I := by
    rw [expect_comm]; exact up_trace hm
  linarith only [h,hr,up_trace hm]

end Layer
#print axioms Layer.kernel_tilt
#print axioms Layer.delta_trace
