module

public import MachineLang
public import Reduction
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
namespace Multi.Exec
noncomputable section
open scoped Classical

universe v
variable {X : Type v} {Γ : X → Env} {n : X → ℕ}

def maskDigits {D : Type} {b : ℕ} (e : D ≃ Fin b) : Finset D ≃ (Fin b → Fin 2) :=
  letI := Fintype.ofEquiv (Fin b) e.symm
  { toFun := fun a i => if e.symm i ∈ a then 1 else 0
    invFun := fun f => Finset.univ.filter fun c => f (e c) = 1
    left_inv := by intro a; ext c; simp
    right_inv := by
      intro f
      funext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      split <;> omega }

/-- Coordinate `e c` is the exponent of the bit representing `c`. -/
def maskEquiv {D : Type} {b : ℕ} (e : D ≃ Fin b) : Finset D ≃ Fin (2^b) :=
  (maskDigits e).trans finFunctionFinEquiv

theorem maskDigit {D : Type} {b : ℕ} (e : D ≃ Fin b) (a : Finset D) (c : D) :
    (maskEquiv e a).val / 2^(e c).val % 2 = 1 ↔ c ∈ a := by
  change (finFunctionFinEquiv.symm (finFunctionFinEquiv (maskDigits e a)) (e c)).val = 1 ↔ _
  rw [Equiv.symm_apply_apply]
  by_cases h : c ∈ a <;> simp [maskDigits, h]

theorem maskBit {D : X → Type} [∀ x, Fintype (D x)] {b : X → ℕ}
    (e : ∀ x, D x ≃ Fin (b x)) (a : ∀ x, Finset (D x)) (c : ∀ x, D x)
    (ha : N Γ (fun x => (maskEquiv (e x) (a x)).val))
    (hc : N Γ (fun x => (e x (c x)).val)) (hb : N Γ (fun x => 2^(b x))) :
    P Γ (fun x => c x ∈ a x) := by
  refine (((ha.div (hc.pow2 hb)).mod (N.const 2)).eq (N.const 1)).congr fun x => ?_
  rw [min_eq_left (Nat.pow_le_pow_right (by decide : 0 < 2) (e x (c x)).isLt.le)]
  exact maskDigit ..

def coord (n : ℕ) : CodeBit n ≃ Fin (128 * (Nat.log 2 n + 1)) :=
  finProdFinEquiv.trans (finCongr (by omega))

@[simp] theorem coord_val {n : ℕ} (c : CodeBit n) : (coord n c).val = index c := by
  change c.2.val + 32 * c.1.val = c.1.val * 32 + c.2.val
  omega

/-- The two halves of the row array correspond to false and true respectively. -/
def rowEquiv {D : Type} {b : ℕ} (e : D ≃ Fin b) : (Bool × Finset D) ≃ Fin (2*2^b) :=
  (finTwoEquiv.symm.prodCongr (maskEquiv e)).trans finProdFinEquiv

theorem rowDiv {D : Type} {b : ℕ} (e : D ≃ Fin b) (u : Bool × Finset D) :
    (rowEquiv e u).val / 2^b = u.1.toNat := by
  change ((maskEquiv e u.2).val + 2^b * (finTwoEquiv.symm u.1).val) / 2^b = _
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (maskEquiv e u.2).isLt,
    Nat.zero_add]
  cases u.1 <;> rfl

theorem rowMod {D : Type} {b : ℕ} (e : D ≃ Fin b) (u : Bool × Finset D) :
    (rowEquiv e u).val % 2^b = (maskEquiv e u.2).val := by
  change ((maskEquiv e u.2).val + 2^b * (finTwoEquiv.symm u.1).val) % 2^b = _
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (maskEquiv e u.2).isLt]

theorem width (hn : N Γ n) : N Γ (fun x => 128 * (Nat.log 2 (n x) + 1)) :=
  (N.const 128).mul (((N.const 2).log hn).add (N.const 1))

theorem masks (hn : N Γ n) (h2 : ∀ x, 2 ≤ n x) :
    N Γ (fun x => 2^(128 * (Nat.log 2 (n x) + 1))) := by
  refine ((width hn).pow2 (((N.const 2).mul hn).pow 128)).congr fun x => min_eq_left ?_
  have h := code_rows_le (h2 x)
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_finset, card_codeBit] at h
  omega

end
end Multi.Exec
