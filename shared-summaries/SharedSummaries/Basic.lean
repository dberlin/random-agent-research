module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

/-! The promise distribution, binary Walsh characters and transfer constants. -/
@[expose] public section
namespace SharedSummaries
open Finset
noncomputable section

abbrev Bit := ZMod 2
abbrev Word (n : ℕ) := Fin n → Bit

theorem card_word (n : ℕ) : Fintype.card (Word n) = 2^n := by
  simp [Word, Bit, ZMod.card]

def value {n : ℕ} (x : Word n) : ℕ := ∑ i, (x i).val * 2 ^ i.val

def bits (n k : ℕ) : Word n := fun i => (k / 2 ^ i.val : ℕ)

theorem value_succ {n : ℕ} (x : Word (n+1)) :
    value x = (x 0).val + 2 * value (fun i : Fin n => x i.succ) := by
  unfold value
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem value_lt {n : ℕ} (x : Word n) : value x < 2^n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value_succ, pow_succ]
    have := ih (fun i => x i.succ)
    have := (x 0).val_lt
    omega

@[simp] theorem value_bits {n k : ℕ} (hk : k < 2^n) : value (bits n k) = k := by
  induction n generalizing k with
  | zero => simp [value]; symm; simpa using hk
  | succ n ih =>
    rw [pow_succ] at hk
    have ht : (fun i : Fin n => bits (n+1) k i.succ) = bits n (k/2) := by
      funext i
      simp only [bits, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
    rw [value_succ, ht, ih (by omega)]
    simpa [bits, ZMod.val_natCast] using Nat.mod_add_div k 2

@[simp] theorem bits_value {n : ℕ} (x : Word n) : bits n (value x) = x := by
  let e : Fin (2^n) → Word n := fun k => bits n k
  have hi : Function.Injective e := by
    intro i j h
    have he := congrArg value h
    rw [show e i = bits n i by rfl, show e j = bits n j by rfl, value_bits i.isLt,
      value_bits j.isLt] at he
    exact Fin.ext he
  obtain ⟨i, rfl⟩ := ((Fintype.bijective_iff_injective_and_card e).mpr
    ⟨hi, by rw [Fintype.card_fin, card_word]⟩).surjective x
  change bits n (value (bits n i)) = bits n i
  rw [value_bits i.isLt]

def primes (b : ℕ) := (Ico (2^(b-1)) (2^b)).filter Nat.Prime

def sign (z : Bit) : ℝ := if z = 0 then 1 else -1

theorem bit_cases (a : Bit) : a = 0 ∨ a = 1 := by
  have := a.val_lt
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with h|h
  · left; simpa [h] using (ZMod.natCast_zmod_val a).symm
  · right; simpa [h] using (ZMod.natCast_zmod_val a).symm

theorem sign_add (a b : Bit) : sign (a+b) = sign a * sign b := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
    simp [sign, show (1 : Bit) + 1 = 0 by decide]

theorem abs_sign (a : Bit) : |sign a| = 1 := by unfold sign; split <;> simp

def chi {n : ℕ} (a x : Word n) : ℝ := sign (∑ i, a i * x i)
def zeros {n : ℕ} (a : Word n) := (univ.filter fun i => a i = 0).card

def discrepancy (b : ℕ) (f : Word (2*b) → ℝ) (g : ℕ → ℝ) : ℝ :=
  (∑ x : Word (2*b), f x * ∑ p ∈ primes b,
    g p * ((if p ∣ value x then 1 else 0) - 1/(p : ℝ))) / (2:ℝ)^(2*b)

def success (b : ℕ) (D : Word (2*b) → Word b → Prop) : ℝ := by
  classical
  exact (((primes b ×ˢ primes b).filter fun pq => D (bits (2*b) (pq.1*pq.2)) (bits b pq.1) ∨
    D (bits (2*b) (pq.1*pq.2)) (bits b pq.2)).card : ℝ) / ((primes b).card : ℝ)^2

def agrees {b : ℕ} (δ : ℝ) (y p : Word b) : Prop :=
  ((univ.filter fun i => y i = p i).card : ℝ) ≥ (1/2 + δ)*b

theorem plastic_exists : ∃ p : ℝ, 1.32471 < p ∧ p < 1.32472 ∧ p^3 = p+1 := by
  let f : ℝ → ℝ := fun x => x^3 - x - 1
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc (a := (1.324711 : ℝ)) (b := 1.324719)
    (by norm_num) (f := f) (by unfold f; fun_prop) (show (0:ℝ) ∈ Set.Icc _ _ by
      constructor <;> norm_num [f])
  unfold f at he
  exact ⟨p, by linarith [hp.1], by linarith [hp.2], by linarith⟩

def P : ℝ := plastic_exists.choose

theorem P_bounds : 1.32471 < P ∧ P < 1.32472 :=
  ⟨plastic_exists.choose_spec.1, plastic_exists.choose_spec.2.1⟩
theorem P_cubic : P^3 = P+1 := plastic_exists.choose_spec.2.2

def D : ℝ := 1/(2*P^2)
def α : ℝ := (Real.sqrt 2 - 1)/2
def σ : ℝ := Real.sqrt (1 - D*α/(4*(P/2)^3*(1+D)))
def β : ℝ := 1 - 2 * Real.logb 2 P
def τ : ℝ := Real.logb 2 (1+σ^2)
def γ : ℝ := 2 * Real.sqrt 2 / 3

theorem P_pos : 0 < P := by linarith [P_bounds.1]
theorem D_pos : 0 < D := by have := P_pos; unfold D; positivity
theorem alpha_bounds : 0 < α ∧ α < 1/2 := by
  unfold α
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

theorem sigma_radicand_pos : 0 < 1 - D*α/(4*(P/2)^3*(1+D)) := by
  have := D_pos
  have := P_pos
  apply sub_pos.mpr
  rw [div_lt_iff₀ (by positivity)]
  have hp : 1 < P^3 := by linarith [P_cubic]
  nlinarith only [hp, D_pos, mul_lt_mul_of_pos_left alpha_bounds.2 D_pos,
    mul_lt_mul_of_pos_right hp D_pos]

theorem sigma_pos : 0 < σ := Real.sqrt_pos.2 sigma_radicand_pos
theorem sigma_sq : σ^2 = 1 - D*α/(4*(P/2)^3*(1+D)) := Real.sq_sqrt sigma_radicand_pos.le
theorem sigma_lt_one : σ < 1 := by
  have := D_pos
  have := P_pos
  have := alpha_bounds.1
  have h : 0 < D*α/(4*(P/2)^3*(1+D)) := by positivity
  nlinarith [sigma_sq]

theorem beta_pos : 0 < β := by
  have h := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) (pow_pos P_pos 2)
    (show P^2 < 2 by nlinarith [P_bounds.1, P_bounds.2])
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  unfold β
  norm_num at h
  linarith

theorem tau_pos : 0 < τ := Real.logb_pos (by norm_num) (by nlinarith [sigma_pos])
theorem gamma_pos : 0 < γ := by unfold γ; positivity
theorem gamma_lt_one : γ < 1 := by
  unfold γ
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

def WalshBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (b : ℕ), 21 ≤ b →
  ∀ (a : Word (2*b)) (g : ℕ → ℝ), (∀ p ∈ primes b, |g p| ≤ 1) →
  |discrepancy b (chi a) g| ≤ C*b*((2:ℝ)^(-β*(b:ℝ)))*σ^(zeros a)

def evenPos {b : ℕ} (i : Fin b) : Fin (2*b) := ⟨2*i.val, by omega⟩

def CellBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (b : ℕ), 21 ≤ b →
  ∀ (S : Finset (Fin b)) (f : Word (2*b) → ℝ) (g : ℕ → ℝ),
  (∀ x, |f x| ≤ 1) → (∀ p ∈ primes b, |g p| ≤ 1) →
  (∀ x y, (∀ i, i ∉ S.image evenPos → x i = y i) → f x = f y) →
  |discrepancy b f g| ≤ C*b^2*γ^S.card

end
end SharedSummaries
