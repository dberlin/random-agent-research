module

public import ChartTaylor

@[expose] public section

namespace SphericalCovering.ChartGaussian.Moments.Mass.Taylor.Grid

/-- The two roots share the panel indices, though their radii differ. -/
def Root (N : ℕ) := 364 ≤ N ∧ N ≤ 365

def radius (N : ℕ) (c : ℚ) := (c + 1/((N:ℚ)-1))*4/5

/-- Exact iteration of the `17/64` step, starting at zero. -/
def center (N j : ℕ) : ℚ := ((97/80)^j - 1)/((N:ℚ)-1)

def target (i : ℕ) : ℚ := 4*i/1000

/-- Choose the last common trunk panel not past the target. At fixed
index the center for root 364 is the larger of the two centers. -/
def source (i : ℕ) := Nat.findGreatest (fun j => (97/80:ℚ)^j ≤ 1+363*target i) 25

def step (N i : ℕ) := (target i - center N (source i))/radius N (center N (source i))

variable {N m i j : ℕ} {c : ℚ}

theorem active_root (hm : m ≤ 365) : Active 364 m ∨ Active 365 m := by
  unfold Active
  omega

theorem source_le (i : ℕ) : source i ≤ 25 := Nat.findGreatest_le _

theorem center_zero (N : ℕ) : center N 0 = 0 := by simp [center]

theorem center_succ (N j : ℕ) :
    center N (j+1) = center N j + radius N (center N j)*(17/64) := by
  unfold center radius
  rw [pow_succ]
  ring

theorem target_bounds (hi : 12 ≤ i) (hi' : i ≤ 85) :
    48/1000 ≤ target i ∧ target i ≤ 34/100 := by
  have hl : (12:ℚ) ≤ i := by exact_mod_cast hi
  have hu : (i:ℚ) ≤ 85 := by exact_mod_cast hi'
  unfold target
  constructor <;> linarith

private theorem gap (hN : Root N) : 363 ≤ (N:ℚ)-1 ∧ (N:ℚ)-1 ≤ 364 := by
  have hl : (364:ℚ) ≤ N := by exact_mod_cast hN.1
  have hu : (N:ℚ) ≤ 365 := by exact_mod_cast hN.2
  constructor <;> linarith

theorem center_bounds (hN : Root N) (hj : j ≤ 25) :
    0 ≤ center N j ∧ center N j ≤ 34/100 := by
  have hl := (gap hN).1
  have hp : 0 < (N:ℚ)-1 := by linarith
  unfold center
  refine ⟨div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hp.le,
    (div_le_iff₀ hp).mpr ?_⟩
  have hu := pow_le_pow_right₀ (show (1:ℚ) ≤ 97/80 by norm_num) hj
  norm_num at hu
  linarith

theorem radius_pos (hN : Root N) (hc : 0 ≤ c) : 0 < radius N c := by
  have hp : 0 < (N:ℚ)-1 := by linarith [(gap hN).1]
  unfold radius
  positivity

private theorem bracket (hi : i ≤ 85) :
    (97/80:ℚ)^source i ≤ 1+363*target i ∧ 1+363*target i < (97/80:ℚ)^(source i+1) := by
  constructor
  · exact Nat.findGreatest_spec (P := fun j => (97/80:ℚ)^j ≤ 1+363*target i)
      (Nat.zero_le 25) (by rw [pow_zero]; exact le_add_of_nonneg_right (by unfold target; positivity))
  by_cases h : source i + 1 ≤ 25
  · exact lt_of_not_ge (Nat.findGreatest_is_greatest
      (P := fun j => (97/80:ℚ)^j ≤ 1+363*target i) (Nat.lt_succ_self (source i)) h)
  rw [show source i + 1 = 26 by have := source_le i; omega]
  have hu : (i:ℚ) ≤ 85 := by exact_mod_cast hi
  unfold target
  norm_num
  linarith

/-- Even for root 365, using the root-364 index does not require
an intermediate panel: `(364/363)*(97/80) < 1 + .8*.27`. -/
theorem step_bound (hN : Root N) (hi : i ≤ 85) :
    0 ≤ step N i ∧ step N i < 27/100 := by
  obtain ⟨hl,hu⟩ := gap hN
  obtain ⟨ha,hb⟩ := bracket hi
  rw [pow_succ] at hb
  have hp : 0 < (N:ℚ)-1 := by linarith
  have ht : 0 ≤ target i := by unfold target; positivity
  have hr := radius_pos hN (center_bounds hN (source_le i)).1
  unfold step
  constructor
  · apply div_nonneg _ hr.le
    rw [sub_nonneg, center, div_le_iff₀ hp]
    linarith only [ha, mul_le_mul_of_nonneg_left hl ht]
  rw [div_lt_iff₀ hr]
  apply lt_of_mul_lt_mul_right _ hp.le
  unfold radius center
  field_simp
  linarith only [hb, ht, mul_le_mul_of_nonneg_left hu ht]

theorem target_eq (hN : Root N) (i : ℕ) :
    target i = center N (source i) + radius N (center N (source i))*step N i := by
  have hr := radius_pos hN (center_bounds hN (source_le i)).1
  rw [step, mul_div_cancel₀ _ hr.ne', add_sub_cancel]

theorem step_small (hN : Root N) (hi : i ≤ 85) : |(step N i : ℝ)| < 1 := by
  obtain ⟨hl,hu⟩ := step_bound hN hi
  rw [abs_of_nonneg (Rat.cast_nonneg.mpr hl)]
  exact_mod_cast hu.trans (by norm_num : (27:ℚ)/100 < 1)

theorem trunk_bound : (17/64:ℚ) < 27/100 := by norm_num

theorem trunk_small : |(17/64:ℝ)| < 1 := by norm_num

theorem center_succ_real (N j : ℕ) :
    (center N (j+1) : ℝ) = (center N j : ℝ) + (radius N (center N j) : ℝ)*(17/64) := by
  simp [center_succ]

theorem target_eq_real (hN : Root N) (i : ℕ) :
    (target i : ℝ) = (center N (source i) : ℝ) +
      (radius N (center N (source i)) : ℝ)*(step N i : ℝ) := by
  rw [target_eq hN i, Rat.cast_add, Rat.cast_mul]

/-- The same geometry works on both the trunk and the short local panels. -/
theorem radius_lt (hN : Root N) (hc : 0 ≤ c) (hc' : c ≤ 34/100) :
    |(radius N c : ℝ)| < 1-(c:ℝ) := by
  have hp := (gap hN).1
  have hu : 1/((N:ℚ)-1) ≤ 1/363 := one_div_le_one_div_of_le (by norm_num) hp
  rw [abs_of_pos (Rat.cast_pos.mpr (radius_pos hN hc))]
  have h : radius N c < 1-c := by unfold radius; linarith
  exact_mod_cast h

theorem valid (hc : 0 ≤ c) (hc' : c ≤ 34/100) (m : ℕ) : Valid m c := by
  have h : (c:ℝ) < 1 := by exact_mod_cast hc'.trans_lt (by norm_num : (34:ℚ)/100 < 1)
  refine ⟨sub_pos.mpr h, ?_⟩
  unfold B
  linarith only [h, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Rat.cast_nonneg.mpr hc)]

private theorem slope (hN : Root N) (hc : 0 ≤ c) (hc' : c ≤ 34/100) (hm : m ≤ N) :
    |((m:ℝ)-1)*(radius N c : ℝ)/B m c| < 1 := by
  have hb := (valid hc hc' m).2
  rw [abs_div, abs_of_pos hb, div_lt_one hb, abs_mul]
  by_cases hz : m = 0
  · simpa [hz, B] using (lt_sub_iff_add_lt.mp (radius_lt hN hc hc'))
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  rw [abs_of_nonneg (sub_nonneg.mpr hm'), abs_of_pos (Rat.cast_pos.mpr (radius_pos hN hc))]
  have hpos : (0:ℚ) < N-1 := by linarith [(gap hN).1]
  have hle : (m:ℚ)-1 ≤ N-1 := sub_le_sub_right (by exact_mod_cast hm) _
  have hmul : ((m:ℚ)-1)*(1/(N-1)) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_one hpos]
    exact hle
  have hmc := mul_nonneg (show 0 ≤ (m:ℚ)-1 by exact_mod_cast sub_nonneg.mpr hm') hc
  have h : ((m:ℚ)-1)*radius N c < 1+((m:ℚ)-1)*c := by
    unfold radius
    linarith only [hmul,hmc]
  unfold B
  exact_mod_cast h

theorem safe (hN : Root N) (hc : 0 ≤ c) (hc' : c ≤ 34/100) (hm : m ≤ N) :
    (row m c (radius N c)).Safe := by
  refine ⟨slope hN hc hc' hm, ?_⟩
  simp only [row]
  split
  · norm_num
  have h := slope hN hc hc' (show m-1 ≤ N by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_one, show (m:ℝ)-1-1 = m-2 by ring] at h
  exact h

theorem ready (hN : Root N) (hc : 0 ≤ c) (hc' : c ≤ 34/100)
    {J : ℕ} {d : Bool → ℕ → Data}
    (rows : ∀ b m, Active N m → Check J (row m c (radius N c))
      (if m < 2 then empty else d b (m-2)) (d b m)) :
    Panel.Ready ⟨c, radius N c, J, d⟩ N :=
  ⟨radius_lt hN hc hc', fun m _ => valid hc hc' m, rows⟩

/-- The short local panel covers the entire price band at scaled distance
at most `1/20`, independently of dimension. -/
theorem local_price (hN : Root N) (hi : 12 ≤ i) (hi' : i ≤ 85)
    {n : ℕ} (hn : 2 ≤ n) {K k : ℝ} (hk : (k-1)/(n-1) = target i)
    (hK : |K-k| ≤ 2/1000*((n:ℝ)-1)) :
    ∃ z : ℝ, |z| ≤ 1/20 ∧ (K-1)/(n-1) = (target i : ℝ) + (radius N (target i) : ℝ)*z := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n-1 := by linarith
  have hr : 1/25 ≤ radius N (target i) := by
    have hu : 1/364 ≤ 1/((N:ℚ)-1) :=
      one_div_le_one_div_of_le (by linarith [(gap hN).1]) (gap hN).2
    unfold radius
    linarith [(target_bounds hi hi').1]
  have hr' : (1:ℝ)/25 ≤ radius N (target i) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hr
  have hrp : (0:ℝ) < radius N (target i) := by linarith
  refine ⟨(K-k)/(n-1)/(radius N (target i) : ℝ), ?_, ?_⟩
  · rw [abs_div, abs_div, abs_of_pos hp, abs_of_pos hrp, div_le_iff₀ hrp]
    exact ((div_le_iff₀ hp).mpr hK).trans (by linarith)
  rw [mul_div_cancel₀ _ hrp.ne', ← hk, ← add_div]
  ring

end SphericalCovering.ChartGaussian.Moments.Mass.Taylor.Grid
