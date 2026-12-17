module
public import SharedSummaries.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace SharedSummaries.AND
open Finset Module
open scoped Classical
variable {n m : ℕ}

theorem chi_add (a x d : Word n) : chi a (x+d) = chi a x * chi a d := by
  simp [chi, mul_add, sum_add_distrib, sign_add]

theorem chi_symm (x y : Word n) : chi x y = chi y x := by
  unfold chi; congr 1; exact sum_congr rfl fun _ _ => mul_comm _ _

theorem chi_one (a : Word n) (i : Fin n) : chi a (Pi.single i 1) = sign (a i) := by
  simp [chi,Pi.single_apply]

theorem chi_sq (a x : Word n) : chi a x ^ 2 = 1 := by
  rw [← sq_abs,chi,abs_sign,one_pow]

theorem orthogonal (x y : Word n) :
    (∑ a, chi a x * chi a y) = if x = y then (2:ℝ)^n else 0 := by
  split
  · rename_i he; subst y; simp [← sq,chi_sq]
  · rename_i he
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by by_contra! h; exact he (funext h)
    have hneg : sign (x i) * sign (y i) = -1 := by
      rcases bit_cases (x i) with h|h <;> rcases bit_cases (y i) with h'|h' <;> simp_all [sign]
    have h := Fintype.sum_equiv (Equiv.addRight (Pi.single i (1:Bit)))
      (fun a => -(chi a x * chi a y)) (fun a => chi a x * chi a y) (by
        intro a
        rw [Equiv.coe_addRight,chi_symm (_+_) x,chi_symm (_+_) y,chi_add,chi_add,chi_one,chi_one,
          chi_symm a x,chi_symm a y,mul_mul_mul_comm (chi x a) (sign _),hneg]; ring)
    rw [sum_neg_distrib] at h; linarith

def hat (f : Word n → ℝ) (a : Word n) : ℝ := (∑ x, f x * chi a x) / 2^n

theorem inversion (f : Word n → ℝ) (x : Word n) : (∑ a, hat f a * chi a x) = f x := by
  unfold hat; simp only [div_mul_eq_mul_div, sum_mul, ← sum_div]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum,orthogonal]
  simp

theorem parseval (f : Word n → ℝ) : (∑ a, (hat f a)^2) = (∑ x, (f x)^2) / 2^n := by
  calc
    _ = ∑ a, hat f a * ((∑ x, f x * chi a x)/2^n) := by simp only [sq,hat]
    _ = _ := by
      simp only [← mul_div_assoc, ← sum_div, mul_sum]
      rw [sum_comm]
      simp_rw [mul_left_comm (hat f _) (f _), ← mul_sum, inversion, sq]

def ind (E : Finset (Word n)) (x : Word n) : ℝ := if x ∈ E then 1 else 0

theorem ind_sum (E : Finset (Word n)) : (∑ x, ind E x) = E.card := by
  simp [ind]

theorem ind_norm (E : Finset (Word n)) : ∑ a, |hat (ind E) a| ≤ Real.sqrt E.card := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Word n)) (fun _ => (1:ℝ)) (fun a => |hat (ind E) a|)
  have hs (x : Word n) : (ind E x)^2 = ind E x := by unfold ind; split <;> norm_num
  simp only [one_mul, one_pow, sq_abs, sum_const, card_univ, card_word, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat, parseval, hs, ind_sum] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  exact h.trans_eq (mul_div_cancel₀ _ (by positivity))

/-- Surjectivity alone makes the comparison output exactly uniform.
Average each translate by lifting the offset to the domain. -/
theorem projection_mean (P : Word n →ₗ[Bit] Word m) (hp : Function.Surjective P)
    (E : Finset (Word m)) (y : Word m) :
    (∑ x, ind E (y + P x)) / (2:ℝ)^n = E.card / (2:ℝ)^m := by
  have he (z : Word m) : (∑ x, ind E (y + P x)) = ∑ x, ind E (z + P x) := by
    obtain ⟨d,hd⟩ := hp (y-z)
    apply Fintype.sum_equiv (Equiv.addRight d); intro x
    rw [Equiv.coe_addRight,map_add,hd]; congr 1; abel
  have hz (x : Word n) : (∑ z, ind E (z + P x)) = E.card :=
    (Fintype.sum_equiv (Equiv.addRight (P x)) _ (ind E) (fun _ => rfl)).trans (ind_sum E)
  have h := sum_congr (s₁ := univ) rfl (fun z _ => he z)
  rw [sum_const,sum_comm] at h
  simp only [hz,sum_const,nsmul_eq_mul,card_univ,card_word,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [div_eq_div_iff (by positivity) (by positivity), mul_comm, mul_comm (E.card:ℝ)]; exact h

#print axioms parseval
#print axioms projection_mean
end SharedSummaries.AND
