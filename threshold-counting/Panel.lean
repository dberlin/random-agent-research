module

public import Blocks

@[expose] public section

namespace ThresholdCounting
noncomputable section
open Finset
open scoped Classical

lemma uniform_mul (m n : ℕ) (hm : 0 < m) (f g : ℕ → ℂ) :
    mix (uniform (m*n)) (fun j => f (j.val % m) * g (j.val / m)) =
      mix (uniform m) (fun i => f i.val) * mix (uniform n) (fun j => g j.val) := by
  rw [mul_comm m n]
  unfold mix
  rw [← Equiv.sum_comp (finProdFinEquiv (m := n) (n := m)), Fintype.sum_prod_type]
  conv_rhs => rw [mul_comm, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [finProdFinEquiv_apply_val, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hm,
    Nat.mod_eq_of_lt i.isLt, Nat.div_eq_of_lt i.isLt, zero_add, uniform, Complex.real_smul,
    Nat.cast_mul, Complex.ofReal_inv, Complex.ofReal_mul, mul_inv]
  ring

lemma packed_mean (l : List Digit) : mix (uniform (period l)) (fun t => packed l t.val) =
    (l.map fun a => mix (uniform a.m) (fun j => a.value j.val)).prod := by
  induction l with
  | nil =>
    change mix (uniform 1) (fun _ => 1) = 1
    simp [mix, uniform]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    exact uniform_mul _ _ a.pos a.value (packed l)

variable {K : Type} [Fintype K] {b : K → ℕ}

abbrev Box (b : K → ℕ) := ∀ i, Block (b i)

def volume (p : Box b) := ∏ i, width (p i)

def allowance (b : K → ℕ) : ℝ := ∏ i, 16 * ((b i : ℝ) + 2)

lemma volume_pos (p : Box b) : 0 < volume p := prod_pos fun _ _ => width_pos _

lemma volume_bound (p : Box b) : volume p ≤ 2^(∑ i, b i) := by
  rw [← prod_pow_eq_pow_sum]; exact prod_le_prod fun _ _ => width_bound _

lemma allowance_pos (b : K → ℕ) : 0 < allowance b := prod_pos fun _ _ => by positivity

lemma box_card [DecidableEq K] (b : K → ℕ) : Fintype.card (Box b) = ∏ i, (2*(b i+2)-1) := by
  rw [Fintype.card_pi]; refine prod_congr rfl fun i _ => ?_; simp [Block]; omega

lemma panel_parameters [DecidableEq K] (b : K → ℕ) :
    Fintype.card (K → Bool) ≤ (∏ i, (b i+2)) ∧
    Fintype.card (Box b) ≤ (∏ i, (b i+2))^2 ∧
    allowance b ≤ ((∏ i, ((b i : ℝ)+2))^5) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.card_pi]; refine prod_le_prod fun i _ => ?_; simp
  · rw [box_card, ← prod_pow]; refine prod_le_prod fun i _ => ?_
    exact (Nat.sub_le _ _).trans (by nlinarith)
  · rw [allowance, ← prod_pow]; refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [pow_succ]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (show (16 : ℝ) ≤ 2^4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) (by simp) 4)

def digits (p : Box b) (o : K → Bool) (s : K → ℤ) :=
  univ.toList.map fun i => thresholdDigit (p i) (o i) (s i)

lemma digit_period (p : Box b) (o : K → Bool) (s : K → ℤ) : period (digits p o s) = volume p := by
  have e (l : List Digit) : period l = (l.map Digit.m).prod := by
    induction l <;> simp_all [period]
  rw [e, digits, List.map_map, prod_map_toList]; rfl

lemma digit_budget (p : Box b) (o : K → Bool) (s : K → ℤ) : budget (digits p o s) = allowance b := by
  have e (l : List Digit) : budget l = (l.map Digit.budget).prod := by
    induction l <;> simp_all [budget]
  rw [e, digits, List.map_map, prod_map_toList]; rfl

variable [DecidableEq K]

def answers (s : K → ℤ) (i : K) := decide (0 ≤ s i)

lemma joint_identity (o : K → Bool) (s : K → ℤ) (hs : ∀ i, |s i| < half (b i)) :
    (if answers s = o then (1 : ℂ) else 0) =
    ∑ p : Box b, mix (uniform (volume p)) (fun j => packed (digits p o s) j.val) := by
  have e (p : Box b) : mix (uniform (volume p)) (fun j => packed (digits p o s) j.val) =
      ∏ i, mix (uniform (width (p i))) (fun j => (thresholdDigit (p i) (o i) (s i)).value j.val) := by
    rw [← digit_period p o s, packed_mean, digits, List.map_map, prod_map_toList]; rfl
  simp_rw [e]
  rw [← Fintype.prod_sum (fun i p => mix (uniform (width (b := b i) p))
    (fun j => (thresholdDigit p (o i) (s i)).value j.val))]
  simp_rw [← threshold_identity _ _ (hs _)]
  simp only [Fintype.prod_ite_zero, funext_iff, answers, prod_const_one]

omit [Fintype K] in
def slot (p : Box b) : List K → ℕ → K → ℕ
  | [], _, _ => 0
  | i::l, t, k => if k = i then t % width (p i) else slot p l (t / width (p i)) k

omit [Fintype K] in
lemma slot_bound (p : Box b) (l : List K) (t : ℕ) (i : K) : slot p l t i < width (p i) := by
  induction l generalizing t with
  | nil => exact width_pos _
  | cons k l ih => rw [slot]; split; next e => subst i; exact Nat.mod_lt _ (width_pos _)
                   exact ih _

omit [Fintype K] in
lemma packed_slots (p : Box b) (o : K → Bool) (s : K → ℤ) (l : List K) (hl : l.Nodup) (t : ℕ) :
    packed (l.map fun i => thresholdDigit (p i) (o i) (s i)) t =
    (l.map fun i => (thresholdDigit (p i) (o i) (s i)).value (slot p l t i)).prod := by
  induction l generalizing t with
  | nil => simp [packed]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, packed, List.map_cons, List.prod_cons, ih hl.2, slot, ite_eq_left rfl]
    apply congrArg (_ * ·); apply congrArg List.prod; refine List.map_congr_left fun k hk => ?_
    have h : k ≠ i := by rintro rfl; exact hl.1 hk
    rw [slot, ite_eq_right h]; rfl

def weight (p : Box b) (o : K → Bool) (t : ℕ) := ∏ i, scalar (p i) (o i) (slot p univ.toList t i)
def frequency (p : Box b) (t : ℕ) (i : K) := freq (p i) (slot p univ.toList t i)

lemma weight_bound (p : Box b) (o : K → Bool) (t : ℕ) :
    ‖weight p o t‖ ≤ (Fintype.card (K → Bool) : ℝ)⁻¹ := by
  rw [weight, norm_prod]
  calc
    _ ≤ ∏ _ : K, (1/2 : ℝ) := prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
      scalar_bound _ _ _ (slot_bound p _ _ i)
    _ = _ := by simp

lemma packed_phases (p : Box b) (o : K → Bool) (s : K → ℤ) (t : ℕ) :
    packed (digits p o s) t = weight p o t * ∏ i, turn (frequency p t i * s i) := by
  rw [digits, packed_slots _ _ _ _ (nodup_toList _), prod_map_toList, weight, ← prod_mul_distrib]
  rfl

end
end ThresholdCounting
