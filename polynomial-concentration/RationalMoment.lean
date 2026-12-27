module

public import RationalDraw
public import RationalWalsh

@[expose] public section
noncomputable section
namespace RationalDraw.Law
open Finset JumpCharge RationalWalsh
open scoped BigOperators RealInnerProductSpace

variable {I E : Type*} [DecidableEq I] [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : Law X}

private theorem agree (S : Finset I) (z u : Cube I) :
    (if ∀ i ∈ S, z i = u i then (1 : ℝ) else 0) =
      (1/2 : ℝ)^S.card * ∑ V ∈ S.powerset, walsh V z * walsh V u := by
  let f (x : Cube I) (i : I) := if x i then (-1 : ℝ) else 1
  have he := prod_one_add (f := fun i => f z i * f u i) S
  simp only [prod_mul_distrib] at he
  change _ = (1/2 : ℝ)^S.card * ∑ V ∈ S.powerset, (∏ i ∈ V, f z i) * ∏ i ∈ V, f u i
  rw [← he]
  split
  · rename_i h
    have e : (∏ i ∈ S, (1 + f z i * f u i)) = ∏ _i ∈ S, (2 : ℝ) := by
      apply prod_congr rfl
      intro i hi
      unfold f
      rw [h i hi]; split <;> norm_num
    rw [e, prod_const, ← mul_pow]; norm_num
  · rename_i h
    push Not at h
    obtain ⟨i, hi, hn⟩ := h
    rw [prod_eq_zero hi, mul_zero]
    unfold f
    cases hz : z i <;> cases hu : u i <;> simp [hz, hu] at hn ⊢

variable {g : (∀ i, X i) → E} {a : Finset I → (∀ i, X i) → E}

private theorem kernel (ha : ∀ S, p.Component S (a S)) (hs : ∀ x, ∑ S, a S x = g x)
    (z u : Cube I) :
    p.avg₂ (fun x y => ⟪g (draw x y z), g (draw x y u)⟫) =
      ∑ S, ∑ V ∈ S.powerset, (walsh V z * walsh V u) *
        ((1/2 : ℝ)^S.card * p.mean (fun x => ‖a S x‖ ^ 2)) := by
  simp only [← hs, sum_inner]
  simp only [inner_sum]
  rw [p.avg₂_sum univ (fun S x y => ∑ R, ⟪a S (draw x y z), a R (draw x y u)⟫)]
  apply sum_congr rfl
  intro S _
  rw [p.avg₂_sum univ (fun R x y => ⟪a S (draw x y z), a R (draw x y u)⟫)]
  simp only [covariance (ha _) (ha _), ← sum_mul]
  rw [sum_eq_single S]
  · rw [← mul_assoc, mul_comm _ ((1/2 : ℝ)^S.card), ← agree]
    simp [ite_mul]
  · intro R _ h; simp [Ne.symm h]
  · simp

private theorem coeff_square (f : Cube I → E) (T : Finset I) :
    ‖coeff f T‖ ^ 2 = 𝔼 z, 𝔼 u, (walsh T z * walsh T u) * ⟪f z, f u⟫ := by
  simp only [← real_inner_self_eq_norm_sq, coeff, real_inner_smul_left,
    real_inner_smul_right, sum_inner, inner_sum, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [real_inner_comm]; ring

private theorem commute (p : Law X) (f : Cube I → (∀ i, X i) → (∀ i, X i) → ℝ) :
    p.avg₂ (fun x y => 𝔼 z, f z x y) = 𝔼 z, p.avg₂ (f z) := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [p.avg₂_smul, p.avg₂_sum univ f]

/-- Exact second moment of a selector Walsh coefficient, before averaging levels. -/
theorem coefficient_moment (ha : ∀ S, p.Component S (a S)) (hs : ∀ x, ∑ S, a S x = g x)
    (T : Finset I) :
    p.avg₂ (fun x y => ‖coeff (fun z => g (draw x y z)) T‖ ^ 2) =
      ∑ S, if T ⊆ S then (1/2 : ℝ)^S.card * p.mean (fun x => ‖a S x‖ ^ 2) else 0 := by
  simp only [coeff_square]
  rw [commute p (fun z x y => 𝔼 u, (walsh T z * walsh T u) *
    ⟪g (draw x y z), g (draw x y u)⟫)]
  have he (z : Cube I) := commute p (fun u x y => (walsh T z * walsh T u) *
    ⟪g (draw x y z), g (draw x y u)⟫)
  simp only [he, avg₂_smul, kernel ha hs, mul_sum, expect_sum_comm]
  apply sum_congr rfl
  intro S _
  have hw (V : Finset I) (b : ℝ) : (𝔼 z, 𝔼 u,
      (walsh T z * walsh T u) * (walsh V z * walsh V u * b)) =
        if T = V then b else 0 := by
    have h (z u : Cube I) : (walsh T z * walsh T u) * (walsh V z * walsh V u * b) =
        (walsh T z * walsh V z) * (walsh T u * walsh V u) * b := by ring
    simp only [h, ← expect_mul, ← mul_expect, SpectralThinning.walsh_pair]
    split <;> ring
  simp only [hw, sum_ite_eq, mem_powerset]

omit [Fintype I] in
private theorem uniform_card (S : Finset I) :
    (∑ V ∈ S.powerset, (V.card : ℝ)) = 2^S.card * (S.card : ℝ) / 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have he : (∑ V ∈ S.powerset, ((insert i V).card : ℝ)) =
        ∑ V ∈ S.powerset, ((V.card : ℝ) + 1) := by
      apply sum_congr rfl
      intro V hv
      rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hv) hi), Nat.cast_add, Nat.cast_one]
    rw [sum_powerset_insert hi, he, sum_add_distrib, ih, sum_const, card_powerset,
      nsmul_eq_mul, card_insert_of_notMem hi, pow_succ]
    push_cast; ring

omit [Fintype I] in
private theorem uniform_sqrt (S : Finset I) : Real.sqrt S.card / 2 ≤
    (∑ V ∈ S.powerset, Real.sqrt V.card) * (1/2 : ℝ)^S.card := by
  by_cases h : S.card = 0
  · rw [h, Nat.cast_zero, Real.sqrt_zero, zero_div]; positivity
  apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt S.card by positivity)
  rw [← mul_div_assoc, ← sq, Real.sq_sqrt (by positivity), ← mul_assoc, mul_sum]
  have he : (S.card : ℝ) / 2 = (∑ V ∈ S.powerset, (V.card : ℝ)) * (1/2 : ℝ)^S.card := by
    rw [uniform_card, div_mul_eq_mul_div, mul_right_comm, ← mul_pow]
    norm_num
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro V hV
  have hle : (V.card : ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card (mem_powerset.mp hV))
  exact (Real.sq_sqrt (by positivity : (0 : ℝ) ≤ V.card)).symm.trans_le (by
    rw [sq]; exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _))

/-- Reduction of the product moment to the averaged fair-sign one. -/
theorem comparison (ha : ∀ S, p.Component S (a S)) (hs : ∀ x, ∑ S, a S x = g x) :
    (∑ S, Real.sqrt S.card * p.mean (fun x => ‖a S x‖ ^ 2)) / 2 ≤
      p.avg₂ (fun x y => ∑ T, Real.sqrt T.card * ‖coeff (fun z => g (draw x y z)) T‖ ^ 2) := by
  rw [p.avg₂_sum univ (fun T x y => Real.sqrt T.card * ‖coeff (fun z => g (draw x y z)) T‖ ^ 2)]
  simp only [avg₂_smul, coefficient_moment ha hs, mul_sum, mul_ite, mul_zero, sum_div]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro S _
  rw [← sum_filter, show univ.filter (fun T => T ⊆ S) = S.powerset by ext; simp,
    ← sum_mul, ← mul_assoc, mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right (uniform_sqrt S)
  exact sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => p.nonneg _ _) (sq_nonneg _)

end RationalDraw.Law
