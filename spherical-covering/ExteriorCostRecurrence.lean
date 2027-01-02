module

public import ExteriorFieldCost

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.FieldCost
open C16 C14 Diagonal Real Set Finset

variable {s : Strip} {τ x w u v ν : ℝ} {m j : ℕ}

/-! Transport the Taylor coefficients before truncating. The first index of
`coeffAt` is the difference m−j, so none of the following shifts requires
extending the triangular array by zero. -/

private lemma lower_pos (ht : τ ∈ Icc (0:ℝ) (1/41)) (d : ℕ) :
    0 < 1+((d:ℝ)-1)*τ := by
  linarith [ht.2,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) ht.1]

private lemma initial_raise (ht : τ ∈ Icc (0:ℝ) (1/41)) (d j : ℕ) :
    (1+((d:ℝ)+j)*τ)*initialAt τ u v (d+2) j =
      (1+((d:ℝ)-1)*τ)*initialAt τ u v d j := by
  have ht₀ := ht.1
  induction j using Nat.twoStepInduction with
  | zero =>
    rw [initialAt,initialAt,initialZero]
    push_cast
    field_simp
    ring
  | one =>
    rw [initialAt,initialAt]
    push_cast
    rw [show (d:ℝ)+2-1 = d+1 by ring]
    rw [mul_one_div,div_self (by positivity),mul_one_div,div_self (lower_pos ht d).ne']
  | more j ih _ =>
    rw [initialAt,initialAt]
    push_cast
    rw [show (d:ℝ)+(j+2) = d+2+j by ring]
    field_simp
    linear_combination ih

private lemma coeff_raise (ht : τ ∈ Icc (0:ℝ) (1/41)) (d j l : ℕ) :
    (1+((d:ℝ)+j)*τ)*coeffAt τ u v (d+2) j l =
      (1+((d:ℝ)+l-1)*τ)*coeffAt τ u v d j l := by
  induction l using Nat.twoStepInduction with
  | zero => simpa only [coeffAt,Nat.cast_zero,add_zero] using initial_raise (u := u) (v := v) ht d j
  | one =>
    rw [coeffAt,coeffAt]
    push_cast
    have h := initial_raise (u := u) (v := v) ht (d+1) (j+1)
    push_cast at h
    linear_combination -(1+((d:ℝ)+j)*τ)*h
  | more l ih _ =>
    rw [coeffAt,coeffAt]
    push_cast
    field_simp
    linear_combination (1+((d:ℝ)+l+1)*τ)*ih

private lemma coeff_pair (ht : τ ∈ Icc (0:ℝ) (1/41)) (d j l : ℕ) :
    (1+((d:ℝ)+j)*τ)*coeffAt τ u v d (j+2) l =
      (j+(l:ℝ)+1)*coeffAt τ u v d j l := by
  have ht₀ := ht.1
  induction l using Nat.twoStepInduction with
  | zero =>
    rw [coeffAt,coeffAt,initialAt]
    push_cast
    field_simp
    ring
  | one =>
    rw [coeffAt,coeffAt,initialAt]
    push_cast
    rw [show (d:ℝ)+(j+2) = d+1+(j+1) by ring]
    field_simp
  | more l ih _ =>
    rw [coeffAt,coeffAt]
    push_cast
    field_simp
    linear_combination (1+((d:ℝ)+l-1)*τ)*(j+(l:ℝ)+3)*ih

private lemma coeff_shift (ht : τ ∈ Icc (0:ℝ) (1/41)) (d j l : ℕ) :
    ((l:ℝ)+1)*coeffAt τ u v d (j+1) (l+1) =
      -(j+(l:ℝ)+1)*coeffAt τ u v (d+1) j l := by
  have ht₀ := ht.1
  induction l using Nat.twoStepInduction with
  | zero =>
    rw [coeffAt,coeffAt,initialAt]
    push_cast
    rw [show (d:ℝ)+(j+1) = d+1+j by ring]
    field_simp
    ring
  | one =>
    rw [coeffAt,coeffAt,coeffAt]
    push_cast
    have h := initial_raise (u := u) (v := v) ht d (j+1)
    push_cast at h
    linear_combination -((j:ℝ)+2)*h
  | more l ih _ =>
    rw [show l+2+1 = l+1+2 by omega,coeffAt,coeffAt]
    push_cast
    field_simp
    linear_combination (1+((d:ℝ)+l)*τ)*(j+(l:ℝ)+3)*((l:ℝ)+2)*((l:ℝ)+3)*ih

private lemma pair_step (ht : τ ∈ Icc (0:ℝ) (1/41)) (d j l : ℕ) :
    coeffAt τ u v d (j+2) (l+1) - ((j:ℝ)+1)*(1+((d:ℝ)+j)*τ)⁻¹*coeffAt τ u v d j (l+1) =
      -coeffAt τ u v (d+1) (j+1) l := by
  have ht₀ := ht.1
  have h₁ := coeff_pair (u := u) (v := v) ht d j (l+1)
  have h₂ := coeff_shift (u := u) (v := v) ht d (j+1) l
  push_cast at h₁ h₂
  field_simp
  apply mul_left_cancel₀ (by positivity : (j+(l:ℝ)+2) ≠ 0)
  linear_combination ((j:ℝ)+1)*h₁ + (1+((d:ℝ)+j)*τ)*h₂

private lemma zero_step (ht : τ ∈ Icc (0:ℝ) (1/41)) (d l : ℕ) :
    coeffAt τ u v (d+2) 0 (l+2) - (1-τ*(1+(d:ℝ)*τ)⁻¹)*coeffAt τ u v d 0 (l+2) =
      τ*coeffAt τ u v (d+2) 0 l := by
  have ht₀ := ht.1
  have h := coeff_raise (u := u) (v := v) ht d 0 l
  rw [coeffAt,coeffAt]
  push_cast at h ⊢
  simp only [zero_add,add_zero] at h ⊢
  field_simp
  linear_combination (1+((d:ℝ)-1)*τ)*h

private lemma sum_shift (f g : ℕ → ℝ) (a : ℝ) (h₀ : f 0 = a)
    (hs : ∀ l, f (l+1) = -g l) (N : ℕ) :
    (∑ l ∈ range (N+1), f l*x^l) - (a-x*∑ l ∈ range (N+1), g l*x^l) =
      x*(g N*x^N) := by
  induction N with
  | zero => simp [h₀]
  | succ N ih =>
    rw [sum_range_succ,sum_range_succ (fun l => g l*x^l),hs,pow_succ]
    linear_combination ih

private lemma sum_double (f g : ℕ → ℝ) (a b : ℝ)
    (h₀ : f 0 = 0) (h₁ : f 1 = b) (hs : ∀ l, f (l+2) = a*g l) (N : ℕ) :
    (∑ l ∈ range (N+2), f l*x^l) - b*x - a*x^2*(∑ l ∈ range (N+2), g l*x^l) =
      -(a*x^2)*(g N*x^N+g (N+1)*x^(N+1)) := by
  induction N with
  | zero => norm_num [sum_range_succ,h₀,h₁]
  | succ N ih =>
    rw [sum_range_succ,sum_range_succ (fun l => g l*x^l),hs,pow_add x N 2]
    linear_combination ih

lemma approxM_one_remainder (ht : τ ∈ Icc (0:ℝ) (1/41)) (m : ℕ) :
    approxM τ u v x (m+1) 1 - ((1+((m:ℝ)-1)*τ)⁻¹-x*approxM τ u v x (m+1) 0) =
      x*(coeffAt τ u v (m+1) 0 179*x^179) := by
  simp only [approxM,Nat.add_sub_cancel,Nat.sub_zero]
  refine sum_shift _ _ _ (by rw [coeffAt,initialAt,one_div]) (fun l => ?_) 179
  have h := coeff_shift (u := u) (v := v) ht m 0 l
  push_cast at h
  apply mul_left_cancel₀ (by positivity : (l:ℝ)+1 ≠ 0)
  linear_combination h

lemma approxM_pair_remainder (ht : τ ∈ Icc (0:ℝ) (1/41)) (hj : j ≤ m) :
    approxM τ u v x (m+2) (j+2) -
      (((j:ℝ)+1)*(1+(m:ℝ)*τ)⁻¹*approxM τ u v x m j-x*approxM τ u v x (m+2) (j+1)) =
        x*(coeffAt τ u v (m-j+1) (j+1) 179*x^179) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp only [approxM,show d+j+2-(j+2) = d by omega,show d+j+2-(j+1) = d+1 by omega,
    Nat.add_sub_cancel,Nat.cast_add]
  have h := sum_shift (x := x)
    (fun l => coeffAt τ u v d (j+2) l - ((j:ℝ)+1)*(1+((d:ℝ)+j)*τ)⁻¹*coeffAt τ u v d j l)
    (coeffAt τ u v (d+1) (j+1)) 0
    (by rw [coeffAt,coeffAt,initialAt];ring) (pair_step ht d j) 179
  simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum] at h
  linear_combination h

lemma coeffAt_linear (ht : τ ∈ Icc (0:ℝ) (1/41)) (m : ℕ) :
    coeffAt τ u v m 0 1 = -1 := by
  have ht₀ := ht.1
  rw [coeffAt,initialAt]
  push_cast
  simp only [add_zero,add_sub_cancel_right]
  field_simp

lemma approxM_zero_remainder (ht : τ ∈ Icc (0:ℝ) (1/41)) (m : ℕ) :
    (1-τ*x^2)*approxM τ u v x (m+2) 0 -
      ((1-τ*(1+(m:ℝ)*τ)⁻¹)*approxM τ u v x m 0-τ*x*(1+(m:ℝ)*τ)⁻¹) =
        -(τ*x^2)*(coeffAt τ u v (m+2) 0 178*x^178+coeffAt τ u v (m+2) 0 179*x^179) := by
  have ht₀ := ht.1
  have h := sum_double (x := x)
    (fun l => coeffAt τ u v (m+2) 0 l - (1-τ*(1+(m:ℝ)*τ)⁻¹)*coeffAt τ u v m 0 l)
    (coeffAt τ u v (m+2) 0) τ (-τ*(1+(m:ℝ)*τ)⁻¹)
    (by rw [coeffAt,coeffAt,initialAt,initialAt,initialZero];field_simp;ring)
    (by rw [coeffAt_linear ht,coeffAt_linear ht];ring) (zero_step ht m) 178
  simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum] at h
  simp only [approxM,Nat.sub_zero]
  linear_combination h

/-! Majorize the two starting coefficients for arbitrary admissible seeds.
The Wallis polynomials are bounded by integer Horner evaluation, rounding
each division by 41 upward. -/

private def rowCap : List ℤ → ℕ
  | [] => 0
  | a::p => a.natAbs + (rowCap p+40)/41

private lemma row_bound (ht : τ ∈ Icc (0:ℝ) (1/41)) (p : List ℤ) :
    |AxisPolynomial.P.row τ p| ≤ (rowCap p:ℝ) := by
  induction p with
  | nil => simp [rowCap,AxisPolynomial.P.row,AxisPolynomial.Dense.eval]
  | cons a p ih =>
    change |(a:ℝ)+τ*AxisPolynomial.P.row τ p| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [rowCap,Nat.cast_add,← Int.cast_natCast a.natAbs,Int.natCast_natAbs,Int.cast_abs,
      abs_mul,abs_of_nonneg ht.1]
    apply add_le_add le_rfl
    refine (mul_le_mul ht.2 ih (abs_nonneg _) (by norm_num)).trans ?_
    rw [mul_comm,mul_one_div,div_le_iff₀ (by norm_num : (0:ℝ) < 41)]
    exact_mod_cast (show rowCap p ≤ (rowCap p+40)/41*41 by omega)

private lemma seed_bound (ht : τ ∈ Icc (0:ℝ) (1/41))
    (hw : w ∈ Icc (125331413731550025119/10^20:ℝ) (125331413731550025122/10^20))
    {p : List ℤ} (hp : rowCap p ≤ 18014398509481984) (hu : |u-seedValue w τ p| ≤ 1/10^24) :
    |u| ≤ 2 := by
  have hb : |AxisPolynomial.P.row τ p| ≤ 18014398509481984 :=
    (row_bound ht p).trans (by exact_mod_cast hp)
  have hw' : |w| ≤ 1.3 := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub u (seedValue w τ p)).trans hu)).trans ?_
  rw [seedValue,abs_mul]
  have he := abs_add_le (1:ℝ) (τ*AxisPolynomial.P.row τ p/(den:ℝ))
  rw [abs_one,abs_div,abs_mul,abs_of_nonneg ht.1] at he
  have hh := mul_le_mul ht.2 hb (abs_nonneg _) (by norm_num)
  norm_num [den] at he ⊢
  linarith only [mul_le_mul hw' he (abs_nonneg _) (by norm_num),hh]

private lemma Cell.initial_bound (hc : Cell s τ x w u v ν) (d j : ℕ) :
    |initialAt τ u v d j| ≤ ((2^(j/2+1)*(j/2).factorial:ℕ):ℝ) := by
  have ht := hc.inv_dim.1
  induction j using Nat.twoStepInduction with
  | zero =>
    norm_num [initialAt]
    induction d using Nat.twoStepInduction with
    | zero => exact seed_bound hc.inv_dim hc.wallis (by decide +kernel) hc.seed₀
    | one => exact seed_bound hc.inv_dim hc.wallis (by decide +kernel) hc.seed₁
    | more d ih _ =>
      rw [initialZero,abs_div,abs_mul,abs_of_pos (lower_pos hc.inv_dim d),
        abs_of_pos (by positivity : 0 < 1+(d:ℝ)*τ),div_le_iff₀ (by positivity)]
      exact (mul_le_mul (show 1+((d:ℝ)-1)*τ ≤ 1+d*τ by linarith) ih (abs_nonneg _)
        (by positivity)).trans_eq (mul_comm _ _)
  | one =>
    rw [initialAt,abs_div,abs_one,abs_of_pos (lower_pos hc.inv_dim d),
      div_le_iff₀ (lower_pos hc.inv_dim d)]
    norm_num
    linarith [hc.inv_dim.2,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) ht]
  | more j ih _ =>
    rw [initialAt,abs_div,abs_mul,abs_of_pos (by positivity : 0 < (j:ℝ)+1),
      abs_of_pos (by positivity : 0 < 1+((d:ℝ)+j)*τ),
      show (j+2)/2 = j/2+1 by omega,Nat.factorial_succ,pow_succ]
    refine (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))).trans ?_
    have he : (j:ℝ)+1 ≤ 2*((j/2:ℕ)+1:ℝ) := by exact_mod_cast (show j+1 ≤ 2*(j/2+1) by omega)
    refine (mul_le_mul he ih (abs_nonneg _) (by positivity)).trans_eq ?_
    push_cast
    ring

private lemma Cell.initial_cap (hc : Cell s τ x w u v ν) (d : ℕ) (hj : j ≤ 30) :
    |initialAt τ u v d j| ≤ 2^62 := by
  refine (hc.initial_bound d j).trans ?_
  have hl : j/2 ≤ 15 := by omega
  exact_mod_cast (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.add_le_add_right hl 1)) (Nat.factorial_le hl)).trans (by decide : _ ≤ 2^62)

private def top : ℕ → ℕ
  | 0 | 1 => 2^64
  | l+2 => top l * ((70+l)*(30+l)*4)

private def bot : ℕ → ℕ
  | 0 | 1 => 1
  | l+2 => bot l * ((l+1)*(l+2)*41)

private lemma bot_pos (l : ℕ) : 0 < bot l := by
  induction l using Nat.twoStepInduction with
  | zero | one => decide
  | more l ih _ => rw [bot];positivity

set_option maxRecDepth 2000 in
private lemma endpoint_check :
    top 178 * 10^22 ≤ bot 178 ∧ top 179 * 10^22 ≤ bot 179 := by decide +kernel

private lemma Cell.abs_x (hc : Cell s τ x w u v ν) : |x| ≤ 2 := by
  rw [abs_le]
  exact ⟨le_trans (by cases s <;> norm_num [Roots.Table.row]) hc.abscissa.1,
    hc.abscissa.2.le.trans (by cases s <;> norm_num [Roots.Table.row])⟩

private lemma Cell.term_bound (hc : Cell s τ x w u v ν) {d : ℕ} (hm : d+j ≤ 29) (l : ℕ) :
    |coeffAt τ u v d j l*x^l| ≤ (top l:ℝ)/bot l := by
  have ht := hc.inv_dim.1
  have hu := hc.inv_dim.2
  have hm' : (d:ℝ)+j ≤ 29 := by exact_mod_cast hm
  induction l using Nat.twoStepInduction with
  | zero =>
    rw [coeffAt,pow_zero,mul_one,top,bot]
    exact (hc.initial_cap d (by omega : j ≤ 30)).trans (by norm_num)
  | one =>
    have hb : 1+((d:ℝ)+j)*τ ≤ 2 := by
      linarith only [mul_le_mul hm' hu ht (by norm_num)]
    rw [coeffAt,pow_one,abs_mul,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 1+((d:ℝ)+j)*τ),
      top,bot]
    exact (mul_le_mul (mul_le_mul hb (hc.initial_cap (d+1) (by omega : j+1 ≤ 30))
      (abs_nonneg _) (by norm_num)) hc.abs_x (abs_nonneg _) (by positivity)).trans (by norm_num)
  | more l ih _ =>
    have hp : 0 < 1+((d:ℝ)+l-1)*τ := by
      simpa only [Nat.cast_add] using lower_pos hc.inv_dim (d+l)
    have hb : 1+((d:ℝ)+l-1)*τ ≤ (70+l)/41 := by
      linarith only [hm',ht,Nat.cast_nonneg (α := ℝ) j,
        mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (d:ℝ)+l)]
    have hj : (j:ℝ)+l+1 ≤ 30+l := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hr := mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul hb hj (by positivity)
      (by positivity)) (by positivity : 0 ≤ ((l:ℝ)+1)*(l+2)))
      (pow_le_pow_left₀ (abs_nonneg x) hc.abs_x 2) (sq_nonneg _) (by positivity)
    rw [coeffAt,pow_add,mul_comm (_ / _),mul_mul_mul_comm,abs_mul,abs_mul _ (x^2),abs_pow,
      abs_of_pos (by positivity : 0 < (1+((d:ℝ)+l-1)*τ)*(j+(l:ℝ)+1)/(((l:ℝ)+1)*(l+2)))]
    refine (mul_le_mul ih hr (by positivity) (by positivity)).trans_eq ?_
    rw [top,bot]
    push_cast
    have hbot : 0 < (bot l:ℝ) := by exact_mod_cast bot_pos l
    field_simp
    ring

lemma Cell.endpoint (hc : Cell s τ x w u v ν) {d l : ℕ} (hm : d+j ≤ 29)
    (hl : l = 178 ∨ l = 179) : |coeffAt τ u v d j l*x^l| ≤ 1/10^22 := by
  refine (hc.term_bound hm l).trans ?_
  have hb : 0 < (bot l:ℝ) := by exact_mod_cast bot_pos l
  rw [div_le_div_iff₀ hb (by norm_num : (0:ℝ) < 10^22),one_mul]
  have hh : top l * 10^22 ≤ bot l := by
    rcases hl with rfl | rfl
    · exact endpoint_check.1
    · exact endpoint_check.2
  exact_mod_cast hh

theorem Cell.approxM_one (hc : Cell s τ x w u v ν) (hm : m+1 ≤ 29) :
    |approxM τ u v x (m+1) 1 - ((1+((m:ℝ)-1)*τ)⁻¹-x*approxM τ u v x (m+1) 0)| ≤
      1/10^19 := by
  rw [approxM_one_remainder hc.inv_dim,abs_mul]
  exact (mul_le_mul hc.abs_x (hc.endpoint (show m+1+0 ≤ 29 from hm) (Or.inr rfl))
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem Cell.approxM_pair (hc : Cell s τ x w u v ν) (hm : m+2 ≤ 29) (hj : j ≤ m) :
    |approxM τ u v x (m+2) (j+2) -
      (((j:ℝ)+1)*(1+(m:ℝ)*τ)⁻¹*approxM τ u v x m j-x*approxM τ u v x (m+2) (j+1))| ≤
      1/10^19 := by
  rw [approxM_pair_remainder hc.inv_dim hj,abs_mul]
  exact (mul_le_mul hc.abs_x (hc.endpoint (by omega : m-j+1+(j+1) ≤ 29) (Or.inr rfl))
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem Cell.approxM_zero (hc : Cell s τ x w u v ν) (hm : m+2 ≤ 29) :
    |approxM τ u v x (m+2) 0 -
      ((1-τ*(1+(m:ℝ)*τ)⁻¹)*approxM τ u v x m 0-τ*x*(1+(m:ℝ)*τ)⁻¹)/(1-τ*x^2)| ≤
      1/10^19 := by
  have ht := hc.inv_dim.1
  have hb : τ*x^2 ≤ 1/2 := by
    have h := pow_le_pow_left₀ (abs_nonneg x) hc.abs_x 2
    rw [sq_abs] at h
    exact (mul_le_mul hc.inv_dim.2 h (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have hp : 0 < 1-τ*x^2 := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,mul_div_cancel₀ _ hp.ne',
    approxM_zero_remainder hc.inv_dim,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ τ*x^2)]
  have he := (abs_add_le _ _).trans (add_le_add
    (hc.endpoint (show m+2+0 ≤ 29 from hm) (Or.inl rfl))
    (hc.endpoint (show m+2+0 ≤ 29 from hm) (Or.inr rfl)))
  exact (mul_le_mul hb he (abs_nonneg _) (by norm_num)).trans (by linarith only [hb])

end SphericalCovering.AngularLoss.Exterior.FieldCost
