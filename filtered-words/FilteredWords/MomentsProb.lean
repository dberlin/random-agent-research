module

public import FilteredWords.Basic

@[expose] public section

/-! # Finite probability toolkit for the moment arguments of note §5

Linearity and monotonicity of `Ex`, Markov's inequality, the Cauchy–Schwarz inequality for `Ex`, and
independence of the coordinates of a uniform element of a function type `ι → Ω`. -/

namespace FilteredWords

open Finset

section Basic

variable {Ω : Type*} [Fintype Ω]

lemma Ex_add (f g : Ω → ℝ) : Ex (fun ω => f ω + g ω) = Ex f + Ex g := by
  simp only [Ex, sum_add_distrib, add_div]

lemma Ex_sub (f g : Ω → ℝ) : Ex (fun ω => f ω - g ω) = Ex f - Ex g := by
  simp only [Ex, sum_sub_distrib, sub_div]

lemma Ex_const_mul (c : ℝ) (f : Ω → ℝ) : Ex (fun ω => c * f ω) = c * Ex f := by
  simp only [Ex, ← mul_sum, mul_div_assoc]

lemma Ex_mul_const (c : ℝ) (f : Ω → ℝ) : Ex (fun ω => f ω * c) = Ex f * c := by
  simp only [Ex, ← sum_mul, div_mul_eq_mul_div]

lemma Ex_div_const (c : ℝ) (f : Ω → ℝ) : Ex (fun ω => f ω / c) = Ex f / c := by
  simp only [Ex, ← sum_div, div_div, mul_comm]

lemma Ex_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    Ex (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, Ex (f i) := by
  simp only [Ex, ← sum_div]
  rw [Finset.sum_comm]

lemma Ex_const [Nonempty Ω] (c : ℝ) : Ex (fun _ : Ω => c) = c := by
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Ex, sum_const, card_univ, nsmul_eq_mul]
  field_simp

lemma Ex_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : Ex f ≤ Ex g :=
  div_le_div_of_nonneg_right (sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

lemma Ex_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ Ex f :=
  div_nonneg (sum_nonneg fun ω _ => h ω) (Nat.cast_nonneg _)

lemma Ex_congr {f g : Ω → ℝ} (h : ∀ ω, f ω = g ω) : Ex f = Ex g := by
  rw [show f = g from funext h]

lemma Pr_nonneg (A : Ω → Prop) : 0 ≤ Pr A := by
  classical
  unfold Pr
  exact Ex_nonneg fun ω => by split_ifs <;> norm_num

lemma Pr_le_one [Nonempty Ω] (A : Ω → Prop) : Pr A ≤ 1 := by
  classical
  unfold Pr
  calc Ex (fun ω => if A ω then (1 : ℝ) else 0) ≤ Ex (fun _ : Ω => (1 : ℝ)) :=
        Ex_mono fun ω => by split_ifs <;> norm_num
    _ = 1 := Ex_const 1

lemma Pr_mono {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : Pr A ≤ Pr B := by
  classical
  unfold Pr
  refine Ex_mono fun ω => ?_
  by_cases hA : A ω
  · simp [hA, h ω hA]
  · simp only [hA, ite_false]
    positivity

/-- `Pr` of an event, written with an arbitrary decidability instance. -/
lemma Pr_eq_Ex (A : Ω → Prop) [DecidablePred A] :
    Pr A = Ex (fun ω => if A ω then (1 : ℝ) else 0) := by
  unfold Pr
  congr 1
  funext ω
  congr 1

lemma Pr_false : Pr (fun _ : Ω => False) = 0 := by
  rw [Pr_eq_Ex]; simp [Ex]

/-- Markov's inequality. -/
lemma markov (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) {a : ℝ} (ha : 0 < a) :
    Pr (fun ω => a ≤ f ω) ≤ Ex f / a := by
  classical
  rw [Pr_eq_Ex, ← Ex_div_const]
  refine Ex_mono fun ω => ?_
  split_ifs with h
  · rw [le_div_iff₀ ha]; linarith
  · exact div_nonneg (hf ω) ha.le

/-- Cauchy–Schwarz for `Ex`. -/
lemma Ex_mul_sq_le (f g : Ω → ℝ) :
    Ex (fun ω => f ω * g ω) ^ 2 ≤ Ex (fun ω => f ω ^ 2) * Ex (fun ω => g ω ^ 2) := by
  simp only [Ex, div_pow]
  rw [div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

/-- Jensen for the square: `(Ex f)^2 ≤ Ex f^2`. -/
lemma Ex_sq_le [Nonempty Ω] (f : Ω → ℝ) : Ex f ^ 2 ≤ Ex (fun ω => f ω ^ 2) := by
  have h := Ex_mul_sq_le f (fun _ => 1)
  simp only [mul_one, one_pow, Ex_const] at h
  simpa using h

end Basic

section Pi

variable {Ω : Type*} [Fintype Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Independence of coordinates: the expectation of a product of functions of distinct coordinates
of a uniform element of `ι → Ω` is the product of the expectations. -/
lemma Ex_pi_prod (g : ι → Ω → ℝ) :
    Ex (fun ω : ι → Ω => ∏ i, g i (ω i)) = ∏ i, Ex (g i) := by
  simp only [Ex]
  rw [← Fintype.prod_sum g, Finset.prod_div_distrib, Fintype.card_fun, prod_const, card_univ,
    Nat.cast_pow]

lemma Ex_pi_prod_subset [Nonempty Ω] (T : Finset ι) (g : ι → Ω → ℝ) :
    Ex (fun ω : ι → Ω => ∏ i ∈ T, g i (ω i)) = ∏ i ∈ T, Ex (g i) := by
  have h := Ex_pi_prod (Ω := Ω) (fun i => if i ∈ T then g i else fun _ => 1)
  have h1 : ∀ ω : ι → Ω, (∏ i, (if i ∈ T then g i else fun _ => (1 : ℝ)) (ω i))
      = ∏ i ∈ T, g i (ω i) := by
    intro ω
    have e := Finset.prod_ite_mem univ T (fun i => g i (ω i))
    rw [univ_inter] at e
    rw [← e]
    refine prod_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  have h2 : (∏ i, Ex (if i ∈ T then g i else fun _ => (1 : ℝ))) = ∏ i ∈ T, Ex (g i) := by
    have e := Finset.prod_ite_mem univ T (fun i => Ex (g i))
    rw [univ_inter] at e
    rw [← e]
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · rfl
    · exact Ex_const 1
  rw [← h2, ← h]
  exact Ex_congr fun ω => (h1 ω).symm

lemma Ex_pi_single [Nonempty Ω] (i : ι) (f : Ω → ℝ) :
    Ex (fun ω : ι → Ω => f (ω i)) = Ex f := by
  simpa using Ex_pi_prod_subset (Ω := Ω) {i} (fun _ => f)

lemma Ex_pi_pair [Nonempty Ω] {i j : ι} (hij : i ≠ j) (f g : Ω → ℝ) :
    Ex (fun ω : ι → Ω => f (ω i) * g (ω j)) = Ex f * Ex g := by
  have h := Ex_pi_prod_subset (Ω := Ω) {i, j} (fun k => if k = i then f else g)
  simp only [prod_pair hij, ite_true, hij.symm, ite_false] at h
  exact h

end Pi

end FilteredWords
