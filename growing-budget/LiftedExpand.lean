module
public import LiftedTrace

@[expose] public section
noncomputable section
namespace GrowingBudget.FreqModel
open Finset Real
variable {m t h : ℕ} {Q : Finset ℕ}

private theorem outside_norm (Z : Finset (Fin m)) (v : ℚ) :
    ‖∑ z : Input m, phase (((2^m + outside Z z : ℕ):ℝ) * (v:ℝ))‖ = 2^m * digitCos Z v := by
  let f (j : Fin m) (b : Bool) := phase ((if j ∈ Z then (if b then (2:ℝ)^j.val else 0) else 0) * (v:ℝ))
  have he (z : Input m) : phase (((2^m + outside Z z : ℕ):ℝ) * (v:ℝ)) =
      phase ((2:ℝ)^m * v) * ∏ j, f j (z j) := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, add_mul, phase_add]
    congr 1
    have e : outside Z z = ∑ j, if j ∈ Z then (if z j then 2^j.val else 0) else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]; rfl
    rw [e, Nat.cast_sum, sum_mul, phase_sum]
    simp [f]
  simp only [he, ← mul_sum]
  rw [norm_mul, norm_phase, one_mul, ← Fintype.prod_sum f, norm_prod]
  have e (j : Fin m) : ‖∑ b, f j b‖ = 2 * (if j ∈ Z then |cos (π * 2^j.val * (v:ℝ))| else 1) := by
    by_cases hj : j ∈ Z
    · simp only [Fintype.sum_bool, f, hj, ite_true, Bool.false_eq_true, ite_false, zero_mul, phase_zero]
      rw [add_comm, phase_digit, mul_assoc]
    · norm_num [Fintype.sum_bool, f, hj]
  simp only [e, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [← prod_filter, filter_mem_eq_inter, univ_inter]; rfl

private theorem periodic (v : ℚ) (n : ℕ) :
    phase (n * (v:ℝ)) = phase (n * ((Int.fract v:ℚ):ℝ)) := by
  rw [Int.fract, Rat.cast_sub, Rat.cast_intCast, mul_sub, phase_sub]
  rw [show (n:ℝ) * ↑⌊v⌋ = ((n * ⌊v⌋ : ℤ):ℝ) by push_cast; rfl, phase_int, star_one, mul_one]

private theorem split_spot {A B : Finset (Fin m)} (hab : Disjoint A B)
    (z : Input m) (u : Row t h → Bits A) (v : Fin h × Bool → Bits B)
    (x : Loc t h → Freq Q) :
    (∏ i, phase (spot A B z u v i * (freq (x i):ℝ))) =
      phase (((2^m + outside (A ∪ B)ᶜ z : ℕ):ℝ) * (delta x : ℝ)) *
      (∏ r, phase (bitSum A (u r) * (rowSum x r : ℝ))) *
      ∏ j, phase (bitSum B (v j) * (colSum x j : ℝ)) := by
  let n := 2^m + outside (A ∪ B)ᶜ z
  have e (i : Loc t h) :
      phase (spot A B z u v i * (freq (x i):ℝ)) =
      phase (n * (freq (x i):ℝ)) *
      phase (bitSum A (u i.1) * (freq (x i):ℝ)) *
      phase (bitSum B (v (i.1.1,i.2)) * (freq (x i):ℝ)) := by
    rw [spot, value_box hab, Nat.cast_add, Nat.cast_add, add_mul, add_mul, phase_add, phase_add]
  simp only [e, prod_mul_distrib]
  have hz : (∏ i, phase (n * (freq (x i):ℝ))) = phase (n * (delta x : ℝ)) := by
    rw [← phase_sum, ← mul_sum, ← Rat.cast_sum, periodic]
    rfl
  rw [hz]
  congr 1
  · congr 1
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_bool, rowSum, Rat.cast_add, mul_add, phase_add, mul_comm]
  · rw [Fintype.prod_prod_type, prod_comm, Fintype.prod_prod_type (α₁ := Fin h) (α₂ := Bool), prod_comm (s := (univ : Finset (Fin h)))]
    refine prod_congr rfl fun c _ => ?_
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun j _ => ?_
    rw [colSum, Rat.cast_sum, mul_sum, phase_sum]

private theorem joint_norm {A B : Finset (Fin m)} (hab : Disjoint A B) (x : Loc t h → Freq Q) :
    ‖∑ z : Input m, ∑ u : Row t h → Bits A, ∑ v : Fin h × Bool → Bits B,
      ∏ i, phase (spot A B z u v i * (freq (x i):ℝ))‖ =
    2^m * exp (2*((t:ℝ)*A.card+B.card)*h*log 2) *
      (digitCos (A ∪ B)ᶜ (delta x) * weight A B x) := by
  simp only [split_spot hab, ← mul_sum, ← sum_mul]
  rw [← Fintype.prod_sum (fun r (u : Bits A) => phase (bitSum A u * (rowSum x r:ℝ))),
    ← Fintype.prod_sum (fun j (v : Bits B) => phase (bitSum B v * (colSum x j:ℝ)))]
  simp only [norm_mul, outside_norm, norm_prod, bitSum_norm, prod_mul_distrib, prod_const, card_univ]
  have e : exp (2*((t:ℝ)*A.card+B.card)*h*log 2) =
      ((2:ℝ)^A.card)^Fintype.card (Row t h) * ((2:ℝ)^B.card)^Fintype.card (Fin h × Bool) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    rw [show 2*((t:ℝ)*A.card+B.card)*h =
      ((A.card * Fintype.card (Row t h) + B.card * Fintype.card (Fin h × Bool):ℕ):ℝ) by
      simp [Row]; ring, exp_nat_mul, exp_log (by norm_num)]
  rw [e, weight]; ring

/-- The unnormalized fourth trace moment is bounded by the sum over the sampled frequencies. -/
theorem lifted_expand {A B : Finset (Fin m)} (hab : Disjoint A B)
    (hp : ∀ q ∈ Q, Nat.Prime q) (hQ : 0 < Q.card) (t h : ℕ) :
    (∑ z : Input m, (trace4 (lifted A B z Q t))^h) ≤
    2^m * exp (2*((t:ℝ)*A.card+B.card)*h*log 2) *
      ((∑ x : Loc t h → Freq Q, digitCos (A ∪ B)ᶜ (delta x) * weight A B x) /
        (Q.card:ℝ)^(4*t*h)) := by
  have nn : 0 ≤ ∑ z : Input m, (trace4 (lifted A B z Q t))^h :=
    sum_nonneg fun _ _ => pow_nonneg (trace4_nonneg _) _
  rw [← abs_of_nonneg nn, ← Real.norm_eq_abs, ← Complex.norm_real]
  have collect {I : Type} [Fintype I] (f : I → ℂ) (r : ℂ) :
      (∑ i, f i / r) = (∑ i, f i) / r := by simp only [div_eq_mul_inv, sum_mul]
  simp only [trace_pow, Complex.ofReal_sum, product_expand hp hQ, collect]
  rw [norm_div, norm_pow, Complex.norm_natCast, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have swap {X Y U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
      (f : X → Y → U → V → ℂ) :
      (∑ x, ∑ y, ∑ u, ∑ v, f x y u v) = ∑ v, ∑ x, ∑ y, ∑ u, f x y u v := by
    rw [sum_comm (s := (univ : Finset V))]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm (s := (univ : Finset V))]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [swap]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun x _ => (joint_norm hab x).le

#print axioms lifted_expand
end GrowingBudget.FreqModel
