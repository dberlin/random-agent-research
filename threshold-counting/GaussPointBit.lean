module
public import GaussFamilyRun
public import CertifiedEvent

@[expose] public section
namespace ThresholdCounting.Normal.Family.Read
open Counted ProductPanel

variable {I J : Type} (io : Order I) (x : I → ℚ)

/-- Coordinate lookup on the rational output, followed by repeated
multiplication on the actual operands. No grid indices are required. -/
def factor (p : I × ℕ) : Counted ℚ := do
  tick (io.items.length + 1 + scalarBits (x p.1) + p.2)
  cpowQ (x p.1) p.2

def term (m : Monomial I) : Counted ℚ := do
  let z ← cprodQ (factor io x) m.powers
  cmul m.coeff z

/-- Scan the supplied monomials and compare the exact sum to the original
threshold. The comparison is charged on the two rational operands. -/
def bit (js : Order J) (f : J → Monomial I) (a : ℚ) : Counted Bool := do
  let z ← csum (fun j => do tick js.items.length; term io x (f j)) js.items
  tick (opCost a z)
  pure (decide (a ≤ z))

lemma term_val (m : Monomial I) : (term io x m).val = eval m x := by
  simp only [term,bind_val,cmul_val,cprodQ_val,factor,cpowQ_val,eval]

lemma bit_val [Fintype J] (js : Order J) (f : J → Monomial I) (a : ℚ) :
    (bit io x js f a).val = decide (a ≤ ∑ j, eval (f j) x) := by
  simp only [bit,bind_val,pure_val,csum_val,term_val,Order.sum_eq']

abbrev factorB (X : ℕ) := X+1+2*(X+1)+X + X*opB (X*X)
abbrev termSize (X : ℕ) := X+(X*X+1)*X
abbrev termB (X : ℕ) := X*(factorB X+opB ((X*X+1)*X))+opB (termSize X)
abbrev bitB (X : ℕ) := sumB X (X+termB X) (termSize X) + (opB (X+(termSize X+1)*X)+0)

variable {X : ℕ}

lemma term_price (hx : ∀ i, Fits (x i) X) (hi : io.items.length ≤ X) (m : Monomial I)
    (hd : m.degree ≤ X) (hc : scalarBits m.coeff ≤ X) (hl : m.powers.length ≤ X) :
    Fits (term io x m).val (termSize X) ∧ (term io x m).cost ≤ termB X := by
  have bits (p : I × ℕ) (hp : p ∈ m.powers) : Fits (factor io x p).val (X*X) := by
    rw [factor,bind_val,cpowQ_val]
    exact ((hx _).pow _).mono (Nat.mul_le_mul_left _ ((degree_le_of_mem hp).trans hd))
  have fee (p : I × ℕ) (hp : p ∈ m.powers) : (factor io x p).cost ≤ factorB X := by
    have h := (degree_le_of_mem hp).trans hd
    rw [factor,bind_cost,tick_cost]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hi 1)
      (hx _).bits) h) ((cpowQ_cost (hx _) _ h).trans (Nat.mul_le_mul_right _ h))
  have used := (cprodQ_fits _ _ bits).mono (Nat.mul_le_mul_left _ hl)
  have charge := (cprodQ_cost _ _ fee bits).trans (Nat.mul_le_mul hl
    (Nat.add_le_add_left (opB_mono (Nat.mul_le_mul_left _ hl)) _))
  rw [term,bind_val,cmul_val,bind_cost,cmul_cost]
  exact ⟨(Fits.ofBits hc).mul used,Nat.add_le_add charge
    (opCost_le' (Fits.ofBits hc) used (Nat.le_add_right _ _) (Nat.le_add_left _ _))⟩

lemma bit_price (hx : ∀ i, Fits (x i) X) (hi : io.items.length ≤ X)
    (js : Order J) (f : J → Monomial I) (a : ℚ) (hj : js.items.length ≤ X)
    (ha : scalarBits a ≤ X) (hd : ∀ j, (f j).degree ≤ X)
    (hm : ∀ j, 1+scalarBits (f j).coeff + (f j).powers.length ≤ X) :
    (bit io x js f a).cost ≤ bitB X := by
  let r := fun j => do tick js.items.length; term io x (f j)
  have valid (j : J) := term_price io x hx hi (f j) (hd j) (by have := hm j; omega)
    (by have := hm j; omega)
  have fit (j : J) (_ : j ∈ js.items) : Fits (r j).val (termSize X) := (valid j).1
  have price (j : J) (_ : j ∈ js.items) : (r j).cost ≤ X+termB X := Nat.add_le_add hj (valid j).2
  have sumFit := csum_fits' r _ hj fit
  rw [bit,bind_cost,bind_cost,tick_cost,pure_cost]
  exact Nat.add_le_add (csum_cost' r _ hj price fit) (Nat.add_le_add
    (opCost_le' (Fits.ofBits ha) sumFit (Nat.le_add_right _ _) (Nat.le_add_left _ _)) le_rfl)

end ThresholdCounting.Normal.Family.Read
