module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace PartialComposition.Secret

variable {m k N R : ℕ} {δ : ℝ}

private theorem exp_upper {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1-x)⁻¹ := by
  rw [← inv_inv (Real.exp x), ← Real.exp_neg]
  apply inv_anti₀ (sub_pos.mpr hx)
  linarith [Real.add_one_le_exp (-x)]

/-- Split off the first `128*m` coordinates. Each group of 128 costs at
    most a factor four in the exponential; extra groups of eight cost at most 16. -/
theorem stageError_binary (hk : 128*m ≤ k) (hd : 8 ∣ k) :
    (2:ℝ)^m * (16^(k/8))⁻¹ * Real.exp (36*k/4096) ≤ ((2:ℝ)^(61*m))⁻¹ := by
  have small : Real.exp (9/128) ≤ 16 :=
    (exp_upper (by norm_num : (9:ℝ)/128 < 1)).trans (by norm_num)
  have block : Real.exp (9/8) ≤ 4 := by
    rw [show (9:ℝ)/8 = (4:ℕ) * (9/32:ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le
      (exp_upper (by norm_num : (9:ℝ)/32 < 1)) 4).trans (by norm_num)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show 16*m ≤ k/8 by omega)
  have split : k = 128*m + 8*t := by omega
  have arg : (36:ℝ)*k/4096 = m*(9/8:ℝ) + t*(9/128:ℝ) := by
    rw [split]; push_cast; ring
  rw [arg, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, ht, pow_add, pow_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (Real.exp_pos _).le block m)
    (pow_le_pow_left₀ (Real.exp_pos _).le small t) (by positivity) (by positivity))
    (by positivity))
  rw [pow_mul]
  field_simp
  rw [← mul_pow, ← mul_pow]
  norm_num

/-- Convert the binary loss to an inverse power of the input size. -/
theorem stageError_size (hm : N^8 ≤ 2^m) (hN : 2 ≤ N) :
    ((2:ℝ)^(61*m))⁻¹ ≤ ((N:ℝ)^20)⁻¹ := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  apply inv_anti₀ (pow_pos (by linarith : (0:ℝ) < N) _)
  rw [Nat.mul_comm, pow_mul]
  calc
    _ ≤ ((N:ℝ)^8)^61 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) _

/-- Accumulating at most `N^6` factors leaves the exponent at most `N⁻¹⁴`. -/
theorem stageError_accumulate (hN : 2 ≤ N) (hR : R ≤ N^6) (hδ : 0 ≤ δ)
    (h : δ ≤ ((N:ℝ)^20)⁻¹) :
    (1+δ)^R - 1 ≤ Real.exp (((N:ℝ)^14)⁻¹) - 1 ∧ Real.exp (((N:ℝ)^14)⁻¹) - 1 < 1/32 := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have pos : (0:ℝ) < N := by linarith
  constructor
  · rw [sub_le_sub_iff_right]
    calc
      _ ≤ (Real.exp δ)^R := pow_le_pow_left₀ (by positivity)
        (by rw [add_comm]; exact Real.add_one_le_exp δ) _
      _ = Real.exp (R*δ) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        apply le_trans (mul_le_mul (show (R:ℝ) ≤ (N:ℝ)^6 by exact_mod_cast hR)
          h hδ (by positivity))
        field_simp
        exact le_rfl
  · have bound : ((N:ℝ)^14)⁻¹ ≤ ((2:ℝ)^14)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hn _)
    have e := (Real.exp_le_exp.mpr bound).trans (exp_upper (by norm_num))
    norm_num at e
    linarith

theorem stageError (hk : 128*m ≤ k) (hd : 8 ∣ k) (hm : N^8 ≤ 2^m) (hN : 2 ≤ N)
    (hR : R ≤ N^6) (hδ : 0 ≤ δ)
    (h : δ ≤ (2:ℝ)^m * (16^(k/8))⁻¹ * Real.exp (36*k/4096)) :
    (1+δ)^R - 1 ≤ 1/32 := by
  have size := h.trans ((stageError_binary hk hd).trans (stageError_size hm hN))
  obtain ⟨a, b⟩ := stageError_accumulate hN hR hδ size
  exact a.trans b.le

#check stageError_binary
#print axioms stageError_binary
#check stageError_size
#print axioms stageError_size
#check stageError_accumulate
#print axioms stageError_accumulate
#check stageError
#print axioms stageError
end PartialComposition.Secret
