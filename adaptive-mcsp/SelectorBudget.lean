module

public import ColumnHits

@[expose] public section
namespace AdaptiveMCSP

/-- In Lemma 3, `t` is the block length `h`. Rounding the missed-seed
threshold up only increases the magnitude of the negative exponent. -/
theorem columnSelector_union_lt_one (G L t Y d q : ℕ) (hL : 0 < L) (hq : 1 ≤ q)
    (hbits : G * L + Y ≤ 6 * t * d) (hY : 16 * L * t * q ≤ Y) (htd : 0 < t * d) :
    ((G * L).choose d : ℝ) * 2 ^ (t * d) * (Y.choose ⌈(1 / (q : ℝ)) * Y⌉₊ : ℝ) *
      Real.exp (-(⌈(1 / (q : ℝ)) * Y⌉₊ : ℝ) * d / (2 * L)) < 1 := by
  let m := ⌈(1 / (q : ℝ)) * Y⌉₊
  have hm : 16 * (L : ℝ) * t ≤ m := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [div_mul_eq_mul_div, one_mul]
    apply (le_div_iff₀ (by exact_mod_cast Nat.zero_lt_of_lt hq : 0 < (q : ℝ))).mpr
    exact_mod_cast hY
  have hcost : ((G * L + t * d + Y : ℕ) : ℝ) < (m : ℝ) * d / (2 * L) := by
    calc
      _ < 8 * (t : ℝ) * d := by
        rw [mul_assoc] at hbits
        exact_mod_cast (show G * L + t * d + Y < 8 * t * d by rw [mul_assoc]; omega)
      _ ≤ _ := by
        apply (le_div_iff₀ (by positivity : 0 < 2 * (L : ℝ))).mpr
        convert mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) d) using 1
        ring
  have count : ((G * L).choose d : ℝ) * 2 ^ (t * d) * (Y.choose m : ℝ) ≤
      Real.exp ((G * L + t * d + Y : ℕ) : ℝ) := by
    calc
      _ ≤ (2 : ℝ) ^ (G * L) * 2 ^ (t * d) * 2 ^ Y := by
        have a : ((G * L).choose d : ℝ) ≤ 2 ^ (G * L) := by
          exact_mod_cast Nat.choose_le_two_pow (G * L) d
        have b : (Y.choose m : ℝ) ≤ 2 ^ Y := by exact_mod_cast Nat.choose_le_two_pow Y m
        gcongr
      _ ≤ _ := by
        rw [← pow_add, ← pow_add, ← mul_one (((G * L + t * d + Y : ℕ) : ℝ)), Real.exp_nat_mul]
        apply pow_le_pow_left₀ (by norm_num)
        simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  refine (mul_le_mul_of_nonneg_right count (Real.exp_pos _).le).trans_lt ?_
  rw [← Real.exp_add, Real.exp_lt_one_iff, neg_mul, neg_div, ← sub_eq_add_neg]
  exact sub_neg.mpr hcost

/-- Integer-only hypotheses for the column selector at rate `1/q`. -/
theorem exists_columnSelector_budget (G L t Y d q : ℕ) (hL : 0 < L) (hq : 1 ≤ q)
    (hbits : G * L + Y ≤ 6 * t * d) (hY : 16 * L * t * q ≤ Y) (htd : 0 < t * d) :
    ∃ r : ColumnSelector G L t Y, ∀ S : ColumnMarks G L, S.card = d →
      ∀ w : S → ColumnLabel t, ((columnMissSeeds r S w).card : ℝ) < (1 / (q : ℝ)) * Y :=
  exists_columnSelector_rate G L t Y d (1 / (q : ℝ)) hL
    (columnSelector_union_lt_one G L t Y d q hL hq hbits hY htd)

#check columnSelector_union_lt_one
#print axioms columnSelector_union_lt_one
#check exists_columnSelector_budget
#print axioms exists_columnSelector_budget
end AdaptiveMCSP
