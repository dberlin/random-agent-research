module

public import LayerTrace

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}

theorem signs_sq (I : Type*) [Fintype I] [DecidableEq I] :
    rmsSq (signs (I := I)) = Fintype.card I := by
  have h (x : Cube I) : signs x = homogeneous I 1 x := by
    unfold signs homogeneous sym
    rw [powersetCard_one,sum_map]
    rfl
  simp only [rmsSq,h,Real.norm_eq_abs,sq_abs]
  simp only [sq,orthog,ite_true,Nat.choose_one_right]

def base (m : ℕ) (y : Cube I) := 𝔼 x, kernel m x y ^ 2

def spread (m : ℕ) (y : Cube I) := 𝔼 x, ((signs y-signs x)*kernel m x y)^2

theorem spread_tilt (hm : 0 < m) (hn : 8*m ≤ Fintype.card I) :
    (𝔼 y : Cube I, (signs y)^2 * spread (4*m) y) ≤ 8640 * (m:ℝ)^3 * (Fintype.card I:ℝ)^2 := by
  have he (x : Cube I) : (𝔼 y, (signs y)^2 * ((signs y-signs x)*kernel (4*m) x y)^2) ≤
      135 * m * (Fintype.card I:ℝ) * (𝔼 y, ((signs y-signs x)*kernel (4*m) x y)^2) := by
    have hp := product (delta_poly (4*m) x) (signs_poly I) (by omega)
    rw [signs_sq] at hp
    simp only [rmsSq,Real.norm_eq_abs,sq_abs,pow_one,mul_comm _ (signs _ ^ 2)] at hp
    push_cast at hp
    refine hp.trans ?_
    rw [mul_right_comm _ _ (Fintype.card I:ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
      linarith only [show (1:ℝ) ≤ m by exact_mod_cast hm]) (by positivity))
      (expect_nonneg fun _ _ => sq_nonneg _)
  unfold spread
  simp only [mul_expect]
  rw [expect_comm]
  refine (expect_le_expect (s := univ) fun x _ => he x).trans ?_
  rw [← mul_expect,expect_comm]
  refine (mul_le_mul_of_nonneg_left (delta_trace (I := I) (m := 4*m) (by omega)) (by positivity)).trans_eq ?_
  push_cast; ring

/-- An elementary finite-cube alternative to Gaussian convergence. The point
    used as center is itself a sign sum. -/
theorem localized (hm : 0 < m) (hn : 8*m ≤ Fintype.card I) :
    ∃ y : Cube I, (m:ℝ)*Fintype.card I ≤ 128 * (signs y)^2 ∧ 0 < base (4*m) y ∧
      (m:ℝ) * spread (4*m) y ≤ 20000 * Fintype.card I * base (4*m) y := by
  let n : ℝ := Fintype.card I
  have hn' : 0 < n := by unfold n; exact_mod_cast (show 0 < Fintype.card I by omega)
  have hp : (0:ℝ) < m := by positivity
  have he : ∃ y : Cube I, 20000*n*(signs y)^2 * base (4*m) y >
      157*n^2*m*base (4*m) y + m*((signs y)^2 * spread (4*m) y) := by
    by_contra! h
    have h' := expect_le_expect (s := univ) fun y _ => h y
    simp only [expect_add_distrib,mul_assoc,← mul_expect] at h'
    have hb : (𝔼 y : Cube I, base (4*m) y) ≤ 64 * (m:ℝ)^3 :=
      (kernel_trace (I := I) (m := 4*m) (by omega)).trans_eq (by push_cast;ring)
    have ht : (m:ℝ)^4*n ≤ (𝔼 y : Cube I, (signs y)^2*base (4*m) y) := kernel_tilt hn
    have hu : (𝔼 y : Cube I, (signs y)^2 * spread (4*m) y) ≤ 8640*(m:ℝ)^3*n^2 := spread_tilt hm hn
    linarith only [h',mul_le_mul_of_nonneg_left hb (show 0 ≤ n^2*m by positivity),
      mul_le_mul_of_nonneg_left ht hn'.le,mul_le_mul_of_nonneg_left hu hp.le,
      show 0 < (m:ℝ)^4*n^2 by positivity]
  obtain ⟨y,hy⟩ := he
  have hb : 0 ≤ base (4*m) y := expect_nonneg fun _ _ => sq_nonneg _
  have hs : 0 ≤ spread (4*m) y := expect_nonneg fun _ _ => sq_nonneg _
  have h₁ : 0 ≤ 157*n^2*m*base (4*m) y := by positivity
  have h₂ : 0 ≤ (m:ℝ)*((signs y)^2*spread (4*m) y) := by positivity
  have hy' := (add_nonneg h₁ h₂).trans_lt hy
  have hb' : 0 < base (4*m) y := pos_of_mul_pos_right hy' (by positivity)
  have hz : 0 < (signs y)^2 := pos_of_mul_pos_right (pos_of_mul_pos_left hy' hb) (by positivity)
  refine ⟨y,?_,hb',?_⟩
  · apply le_of_mul_le_mul_left _ (mul_pos hn' hb')
    change (n*base (4*m) y)*(m*n) ≤ _
    linarith only [hy,h₂,show 0 ≤ n*(signs y)^2*base (4*m) y by positivity]
  · apply le_of_mul_le_mul_left _ hz
    change _ ≤ (signs y)^2*(20000*n*base (4*m) y)
    linarith only [hy,h₁]

end Layer
#print axioms Layer.localized
