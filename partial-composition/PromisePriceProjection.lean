module

public import PromiseExtractionReverse
public import DigitCorrection

@[expose] public section
noncomputable section
namespace PartialComposition.PriceDensity
open Finset ProductLaw Weighted BinExtraction
open scoped Classical
variable {I : Type} [Fintype I] {k q : ℕ}

/-- The unnormalized number of characters in one homogeneous layer. -/
lemma count_layer (hq : 0 < q) (n k : ℕ) (fit : n ≤ q^2*k) :
    (n.choose k : ℝ) ≤ ((2:ℝ)*q)^k * ((2:ℝ)*q)^k := by
  by_cases kn : k ≤ n
  case neg => rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]; positivity
  let x := ((q:ℝ)^2)⁻¹
  have xp : 0 < x := by unfold x; positivity
  have b : x^k * (n.choose k : ℝ) ≤ (x+1)^n := by
    rw [add_pow]
    simpa only [one_pow,mul_one] using single_le_sum
      (f:=fun j => x^j * (1:ℝ)^(n-j) * (n.choose j:ℝ))
      (fun j _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le kn))
  have h : (n:ℝ)*x ≤ k := by
    unfold x
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast fit
  have exp_bound : Real.exp 1 ≤ 4 := by
    have half : Real.exp (1/2) ≤ 2 := by
      have a := Real.add_one_le_exp (-(1/2))
      rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at a
      linarith
    calc
      _ = Real.exp (1/2) * Real.exp (1/2) := by rw [← Real.exp_add]; norm_num
      _ ≤ 2*2 := mul_le_mul half half (Real.exp_pos _).le (by norm_num)
      _ = 4 := by norm_num
  have t : x^k * (n.choose k : ℝ) ≤ (4:ℝ)^k := calc
    _ ≤ (x+1)^n := b
    _ ≤ (Real.exp x)^n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) _
    _ = Real.exp (n*x) := (Real.exp_nat_mul ..).symm
    _ ≤ Real.exp (k*1) := Real.exp_le_exp.mpr (by simpa using h)
    _ = (Real.exp 1)^k := Real.exp_nat_mul ..
    _ ≤ 4^k := pow_le_pow_left₀ (Real.exp_pos _).le exp_bound _
  rw [← mul_pow]
  apply (mul_le_mul_iff_right₀ (pow_pos xp k)).mp
  rw [← mul_pow,show x*(2*q*(2*(q:ℝ)))=4 by unfold x; field_simp; ring]
  exact t

def layer (k : ℕ) (p : Cube I → ℝ) (x : Cube I) :=
  ∑ S ∈ (univ : Finset I).powersetCard k, walshCoeff p S * walsh S x

lemma layer_coeff (p : Cube I → ℝ) (S : Finset I) :
    walshCoeff (layer k p) S = if S.card = k then walshCoeff p S else 0 := by
  unfold walshCoeff layer
  simp only [sum_mul,unifAvg_sum,mul_assoc,unifAvg_mul_left,walsh_orthog]
  simp [mem_powersetCard,walshCoeff]

lemma layer_bound (hq : 0 < q) (fit : Fintype.card I ≤ q^2*k)
    {p : Cube I → ℝ} {a : ℝ} (ha : 0 ≤ a) (cap : ∀ x, |p x| ≤ a) (x : Cube I) :
    |layer k p x| ≤ ((2:ℝ)*q)^k * a := by
  let U := (univ : Finset I).powersetCard k
  have energy : (∑ S ∈ U, (walshCoeff p S)^2) ≤ a^2 := by
    calc
      _ ≤ ∑ S : Finset I, (walshCoeff p S)^2 := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = unifAvg (fun x => p x * p x) := by simp only [walsh_parseval,sq]
      _ ≤ unifAvg (I:=I) (fun _ => a^2) := unifAvg_mono fun y => by
        rw [← sq,← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (cap y) _
      _ = a^2 := unifAvg_const _
  have card : (∑ S ∈ U, (walsh S x)^2) ≤ (((2:ℝ)*q)^k)^2 := by
    rw [sq (((2:ℝ)*q)^k)]
    simpa only [walsh_sq,sum_const,nsmul_eq_mul,mul_one,U,card_powersetCard,card_univ]
      using count_layer hq (Fintype.card I) k fit
  have bound := (sum_mul_sq_le_sq_mul_sq U (walshCoeff p) (fun S => walsh S x)).trans
    (mul_le_mul energy card (by positivity) (sq_nonneg _))
  rw [mul_comm (a^2),← mul_pow] at bound
  change (layer k p x)^2 ≤ _ at bound
  rw [← sq_abs] at bound
  exact le_of_sq_le_sq bound (by positivity)

lemma coeff_low {p : Cube I → ℝ} (h : Deg bit k p) {S : Finset I} (large : k < S.card) :
    walshCoeff p S = 0 := by
  have b : Budget (fun _ : I => 1) bit k p := by
    simpa only [mul_one,id_eq] using budget_subst (w:=fun _ : I => 1) (k:=1) h id
      (fun i => Budget.var i)
  apply budget_iff.mp b S
  simpa using (Nat.cast_lt (α:=ℝ)).mpr large

lemma coeff_sum {A : Type} (s : Finset A) (p : A → Cube I → ℝ) (S : Finset I) :
    walshCoeff (fun x => ∑ a ∈ s, p a x) S = ∑ a ∈ s, walshCoeff (p a) S := by
  simp only [walshCoeff,sum_mul,unifAvg_sum]

lemma coeff_sub (p r : Cube I → ℝ) (S : Finset I) :
    walshCoeff (fun x => p x - r x) S = walshCoeff p S - walshCoeff r S := by
  simp only [walshCoeff,sub_mul,unifAvg_sub]

lemma layer_row {A : Type} [Fintype A] (p : A → Cube I → ℝ) (u : A → ℝ) (x : Cube I) :
    layer k (fun z => ∑ a, p a z*u a) x = ∑ a, layer k (p a) x * u a := by
  unfold layer
  simp only [coeff_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro S _
  have e : walshCoeff (fun z => p a z * u a) S = u a * walshCoeff (p a) S := by
    simp only [walshCoeff,mul_comm (p a _) (u a),mul_assoc,unifAvg_mul_left]
  rw [e]; ring

end PartialComposition.PriceDensity
