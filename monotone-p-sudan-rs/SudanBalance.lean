module
public import SudanCircuit
public import Mathlib.Tactic.GCongr

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical
namespace Sudan

/-- B is real: the continuous range in Lemma 4.3, not just its integer uses. -/
structure Balance (C Q ℓ k : ℕ) (B : ℝ) : Prop where
  c : 1 < C
  lo : 16 ≤ B
  hi : B ≤ 16 * ℓ
  room : 32 * ℓ ≤ Q
  one : 1 ≤ k
  budget : (k : ℝ) * B ≤ 16 * ℓ
  scale : 384 * (C : ℝ) * ℓ^2 * log Q ≤ Q

def bias (ℓ : ℕ) : ℝ := 1 / (12 * ℓ)
def tol (k : ℕ) (Q B : ℝ) : ℝ := 1 / (8*k*(Q/B)^(2*k)*B^k)

namespace Balance
variable {C Q ℓ k : ℕ} {B : ℝ} (h : Balance C Q ℓ k B)
include h

theorem bp : 0 < B := by linarith [h.lo]
theorem ell : 1 ≤ ℓ := by exact_mod_cast (show (1:ℝ) ≤ ℓ by linarith [h.lo,h.hi])
theorem qp : 0 < Q := by have := h.ell; have := h.room; omega
theorem kl : k ≤ ℓ := by
  have : (k : ℝ) ≤ ℓ := by nlinarith [h.budget,h.lo,Nat.cast_nonneg (α := ℝ) k]
  exact_mod_cast this

theorem kap : 2 ≤ Q / B := by
  rw [le_div_iff₀ h.bp]
  have r : 32*(ℓ : ℝ) ≤ Q := by exact_mod_cast h.room
  linarith [h.hi]

theorem range_bias : 0 < bias ℓ ∧ bias ℓ < 1 := by
  have el : (1:ℝ) ≤ ℓ := by exact_mod_cast h.ell
  unfold bias
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem range_tol : 0 < tol k Q B ∧ tol k Q B ≤ 1/2 := by
  have e : (1:ℝ) ≤ k := by exact_mod_cast h.one
  have a := one_le_pow₀ (show 1 ≤ (Q:ℝ)/B by linarith [h.kap]) (n := 2*k)
  have b := one_le_pow₀ (show 1 ≤ B by linarith [h.lo]) (n := k)
  have g : 2 ≤ 8*(k:ℝ)*(Q/B)^(2*k)*B^k :=
    (le_trans (show (2:ℝ) ≤ 8*k by linarith) (le_mul_of_one_le_right (by positivity) a)).trans
      (le_mul_of_one_le_right (by positivity) b)
  exact ⟨one_div_pos.mpr (by linarith),one_div_le_one_div_of_le (by norm_num) g⟩

private theorem square_le_base : 16 * (k:ℝ)^2 ≤ B^k := by
  have aux : ∀ n : ℕ, 1 ≤ n → 16 * (n:ℝ)^2 ≤ B^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simpa using h.lo
    | succ n hn ih =>
      have r : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [pow_succ, Nat.cast_succ]
      exact le_trans (b := (16*(n:ℝ)^2)*16) (by nlinarith)
        (mul_le_mul ih h.lo (by norm_num) (pow_nonneg h.bp.le n))
  exact aux k h.one

theorem layer_le (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 2*k) :
    limit C (bias ℓ) (tol k Q B) j ≤ (Q / B)^j := by
  have a := h.bp
  have b := h.qp
  have ep := h.range_tol.1
  have e := h.ell
  have kp := h.one
  have jh : (j:ℝ) ≤ 2*k := by exact_mod_cast hi
  have jl : (1:ℝ) ≤ j := by exact_mod_cast lo
  have hq : (j:ℝ) / tol k Q B ≤ (Q:ℝ)^(2*k) := by
    calc
      _ = (j:ℝ) * (8*k*(Q/B)^(2*k)*B^k) := by rw [tol, one_div, div_inv_eq_mul]
      _ ≤ (2*k:ℝ) * (8*k*(Q/B)^(2*k)*B^k) := mul_le_mul_of_nonneg_right jh (by positivity)
      _ = 16 * (k:ℝ)^2 * ((Q/B)^(2*k)*B^k) := by ring
      _ ≤ B^k * ((Q/B)^(2*k)*B^k) := mul_le_mul_of_nonneg_right h.square_le_base (by positivity)
      _ = (Q:ℝ)^(2*k) := by rw [div_pow, two_mul k, pow_add, pow_add]; field_simp
  have l := log_le_log (by positivity) hq
  rw [log_pow,Nat.cast_mul,Nat.cast_ofNat] at l
  have np : 0 ≤ log ((j:ℝ) / tol k Q B) := log_nonneg ((one_le_div ep).mpr
    (h.range_tol.2.trans (by linarith)))
  have nq : 0 ≤ log Q := log_nonneg (by exact_mod_cast b)
  unfold limit
  apply pow_le_pow_left₀ (div_nonneg (by positivity) h.range_bias.1.le)
  rw [bias, one_div, div_inv_eq_mul, le_div_iff₀ a]
  calc
    _ ≤ (C:ℝ) * (2*k*log Q) * (12*ℓ) * B := by gcongr
    _ = (24*C*ℓ*log Q) * ((k:ℝ)*B) := by ring
    _ ≤ (24*C*ℓ*log Q) * (16*ℓ) := mul_le_mul_of_nonneg_left h.budget (by positivity)
    _ = 384 * (C:ℝ) * ℓ^2 * log Q := by ring
    _ ≤ _ := h.scale

omit h in
private theorem geom {a : ℝ} (ha : 2 ≤ a) (i : ℕ) :
    (∑ j ∈ range (i+1), a^j) ≤ 2*a^i := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [sum_range_succ,pow_succ]
    nlinarith [show 0 ≤ a^i by positivity]

omit h in
private theorem tail {a : ℝ} (ha : 1 < a) (i m : ℕ) (hi : i ≤ m) :
    (∑ j ∈ Ioc i m, 1 / a^j) ≤ 1/(a-1) * (1/a^i) := by
  have hsub : (∑ j ∈ Ioc i m, 1 / a^j) * (a-1) = 1/a^i - 1/a^m := by
    induction m, hi using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have r : Ioc i (m+1) = insert (m+1) (Ioc i m) := by
        ext j; simp only [mem_Ioc,mem_insert]; omega
      rw [r,sum_insert (by simp),add_mul,ih,pow_succ]
      field_simp
      ring
  rw [one_div (a-1), inv_mul_eq_div, le_div_iff₀ (by linarith),hsub]
  exact sub_le_self _ (by positivity)

theorem geom_error (i m : ℕ) (hi : i ≤ m) :
    (∑ j ∈ Ioc i m, ((Q:ℝ)/B)^j * (1/(Q:ℝ)^j)) ≤ 1/(B-1) * (1/B^i) := by
  have q := h.qp
  have b := h.bp
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (tail (by linarith [h.lo] : 1 < B) i m hi)
  intro j _
  rw [div_pow]; field_simp

theorem up_error : Budgets.up (fun j => ((Q:ℝ)/B)^j) k (tol k Q B) ≤ 1/B^k := by
  have q := h.qp
  have b := h.bp
  have k1 := h.one
  unfold Budgets.up
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg (fun j _ => by positivity)) (geom h.kap k) 2)
    (by positivity)) h.range_tol.1.le) ?_
  rw [tol,two_mul k,pow_add]
  apply le_of_eq
  field_simp
  ring

end Balance
end Sudan
