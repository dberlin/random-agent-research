module
public import Coins
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.GCongr
@[expose] public section

namespace Public
open Filter

def γ (c a n : ℕ) : ℚ := 1 / (2 * (n:ℚ) * tapes c (n^a))
def ε (n : ℕ) : ℚ := 1 / (4 * (n:ℚ))
def walkTrials (c a n : ℕ) := 1024 * n * (n^a)^c * (n^a)^c
def price (c a n : ℕ) := 512 * (4*n) * tapes c n * (2*n*tapes c (n^a))
def tol (c a n : ℕ) : ℚ := 1 / (price c a n : ℚ)
def attempts (c a n : ℕ) := 4 * (4*n^c) * price c a n
def screening (c a n : ℕ) := attempts c a n * (4*n^c)^2

theorem grow {a n : ℕ} (ha : 2 ≤ a) (hn : 2 ≤ n) : 2*n ≤ n^a := by
  calc
    _ ≤ n*n := Nat.mul_le_mul_right _ hn
    _ = n^2 := by ring
    _ ≤ n^a := Nat.pow_le_pow_right (by omega) ha

theorem tapes_pos (c : ℕ) {n : ℕ} (hn : 0 < n) : 0 < tapes c n := by unfold tapes; positivity

theorem cap_small (c : ℕ) {n : ℕ} (hn : 0 < n) : cap c n ≤ 1/4 := by
  have h : (1:ℚ) ≤ n := by exact_mod_cast hn
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [one_le_pow₀ h (n := c)])

theorem γ_pos (c a : ℕ) {n : ℕ} (hn : 0 < n) : 0 < γ c a n := by unfold γ tapes; positivity

theorem γ_small (c a : ℕ) {n : ℕ} (hn : 0 < n) : γ c a n ≤ cap c (n^a) / 4 := by
  have h : (1:ℚ) ≤ n := by exact_mod_cast hn
  unfold γ cap tapes
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  rw [pow_succ]
  have t := mul_le_mul (one_le_pow₀ h (n := a)) h zero_le_one (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right t (show 0 ≤ ((n:ℚ)^a)^c by positivity),
    show 0 ≤ ((n:ℚ)^a)^c by positivity]

theorem ε_depth {n : ℕ} (hn : 0 < n) : ((2*n:ℕ):ℚ)*ε n ≤ 1/2 := by
  unfold ε; push_cast; field_simp; norm_num

theorem precision (c a : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < walkTrials c a n ∧ 1/4 ≤ (walkTrials c a n:ℚ)*(cap c (n^a)/8)^2*ε n := by
  unfold walkTrials cap ε; constructor
  · positivity
  · push_cast; field_simp; norm_num

theorem price_pos (c a : ℕ) {n : ℕ} (hn : 0 < n) : 0 < price c a n := by
  unfold price tapes; positivity

theorem price_mono (c a : ℕ) {n m : ℕ} (hn : 0 < n) (h : n ≤ m) : tol c a m ≤ tol c a n := by
  apply one_div_le_one_div_of_le (by exact_mod_cast price_pos c a hn)
  exact_mod_cast show price c a n ≤ price c a m by unfold price tapes; gcongr

theorem tol_small (c a : ℕ) {n : ℕ} (hn : 0 < n) : tol c a n < 1/4 := by
  apply one_div_lt_one_div_of_lt (by norm_num)
  have h : 4 < price c a n := by
    unfold price; rw [mul_assoc 512, mul_assoc 512]
    have t : 0 < 4*n*tapes c n*(2*n*tapes c (n^a)) := by unfold tapes; positivity
    omega
  exact_mod_cast h

theorem budget (c a : ℕ) {n : ℕ} (hn : 0 < n) :
    (4*n:ℚ) * tapes c n * tol c a n ≤ γ c a n/16 := by
  have hk := tapes_pos c hn
  have hq := tapes_pos c (Nat.pow_pos (n := a) hn)
  unfold tol price γ; push_cast; field_simp; norm_num

theorem filter_precision (c a : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < screening c a n ∧ 1/4 ≤ (screening c a n:ℚ) * (cap c n/2)^2 * (1/(attempts c a n:ℚ)) ∧
    0 ≤ 1/(attempts c a n:ℚ) ∧ 1 ≤ ((attempts c a n:ℚ)+1)*(1/(attempts c a n:ℚ)) ∧
    4*(1/(attempts c a n:ℚ)) ≤ cap c n * tol c a n := by
  have h := price_pos c a hn
  have u : 0 < attempts c a n := by unfold attempts; positivity
  refine ⟨by unfold screening; positivity, ?_, by positivity, ?_, ?_⟩
  · unfold screening cap; push_cast; field_simp; norm_num
  · field_simp; linarith
  · unfold attempts cap tol; push_cast; field_simp; norm_num

/-- An elementary cutoff via a single binomial coefficient. -/
theorem beats (C b : ℕ) : ∀ᶠ n : ℕ in atTop, C*n^b ≤ 16^n := by
  let t := b+1
  filter_upwards [eventually_ge_atTop (2*t + C * 2^t * t.factorial)] with n hn
  have h : n ≤ 2*(n+1-t) := by omega
  have h' : t ≤ n := by omega
  have hc : n.choose t ≤ 2^n := by
    rw [← Nat.sum_range_choose]
    exact Finset.single_le_sum (f := n.choose) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have p : 0 < n := by omega
  apply Nat.le_of_mul_le_mul_left _ p
  calc
    _ = C*n^t := by unfold t; ring
    _ ≤ C * (2*(n+1-t))^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ ≤ C * 2^t * (t.factorial * n.choose t) := by
      rw [mul_pow, ← mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
    _ ≤ n * 16^n := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul (by omega) (hc.trans (Nat.pow_le_pow_left (by decide) _))

theorem eventual_tail (c a : ℕ) : ∀ᶠ n : ℕ in atTop,
    (tapes c n : ℚ)*(1/16:ℚ)^n ≤ γ c a n/8 := by
  filter_upwards [beats 6400 (c+1+1+a*(c+1)),eventually_ge_atTop 1] with n h hn
  have e : tapes c n * (2*n*tapes c (n^a)) * 8 ≤ 16^n := by
    unfold tapes
    rw [pow_add, pow_mul, pow_succ n (c+1)] at h
    convert h using 1; ring
  have p := tapes_pos c (Nat.pow_pos (n := a) hn)
  unfold γ; rw [div_pow,one_pow,div_div,mul_one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_assoc]
  exact_mod_cast e

/-- Uniform dyadic depth, with unused bit patterns assigned to zero. -/
def depthClock (n : ℕ) : Law ℕ :=
  (coinLaw (Fin (2^(n.log2+2)))).map fun j => if j.val < 2*n then j.val else 0

theorem depth_cover {n : ℕ} (hn : 0 < n) (i : ℕ) (hi : i < 2*n) :
    1 ≤ (4*n:ℚ)*(depthClock n).mass i := by
  have h : i < 2^(n.log2+2) := by rw [pow_succ]; have := Nat.lt_log2_self (n := n); omega
  let j : Fin (2^(n.log2+2)) := ⟨i,h⟩
  have m : (coinLaw _).mass j ≤ (depthClock n).mass i := by
    apply (coinLaw (Fin (2^(n.log2+2)))).mono
    intro k; by_cases e : k = j
    · simp [e,j,hi,Law.pure]
    · simp [e,Law.pure]; split_ifs <;> norm_num
  rw [coin_mass,Fintype.card_fin] at m
  have l : 2^(n.log2+2) ≤ 4*n := by
    rw [pow_add]; have := Nat.log2_self_le hn.ne'; omega
  exact le_trans (by rw [mul_one_div,le_div_iff₀ (by positivity),one_mul]; exact_mod_cast l)
    (mul_le_mul_of_nonneg_left m (by positivity))
end Public
