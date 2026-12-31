module
public import CertifiedMonomialCall
public import MixedFamilies

@[expose] public section
namespace ThresholdCounting.Certified.Succinct
open Counted Finset ProductPanel
variable {I K : Type} [DecidableEq I] [Fintype I] [Fintype K]
  {J : K → Type} {ε : ℚ} (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
  (f : ∀ i, J i → Monomial I) (a : K → ℚ) (D U : K → ℕ)

lemma pin_budget {Y : ℕ} (he : 0 < ε) (hL : input io ko js f a D U ε ≤ Y)
    (hE : ⌈1/ε⌉₊ ≤ Y) (hB : PanelCost.size (widths U) ≤ Y) :
    budget io ko js f a D U (Families.tolerance I ε) ≤ Y ^ 10 := by
  let L := input io ko js f a D U ε
  let v := Fintype.card I
  have h16 : Fits (16*((v:ℚ)+1)) (16*(v+1)) := by
    have := Fits.natSelf (16*(v+1)); push_cast at this; exact this
  have tol : scalarBits (Families.tolerance I ε) ≤ 2*(scalarBits ε+16*(v+1)+1) :=
    ((Fits.ofBits le_rfl).div h16).bits
  have n := mis_io io ko js f a ε
  have raw : monoInputSize io ko js f a ε ≤ L := (Nat.le_succ _).trans (raw_le io ko js f a D U ε)
  have size : input io ko js f a D U (Families.tolerance I ε) ≤ 64 * L := by
    have vv : v = io.items.length := io.length.symm
    unfold L input monoInputSize
    omega
  have count : ⌈1/Families.tolerance I ε⌉₊ ≤ 16*(v+1)*⌈1/ε⌉₊ := by
    rw [show Families.tolerance I ε = ε / (((16 : ℕ) : ℚ) * ((v+1 : ℕ) : ℚ)) by
      unfold Families.tolerance; push_cast; rfl]
    exact ceil_scaled_le (m:=16) (c:=v+1) (M:=v+1) le_rfl (by rw [← one_div]; exact Nat.le_ceil _) he
  have big := (mis_two io ko js f a ε).trans (raw.trans hL)
  exact (Nat.add_le_add_right (Nat.add_le_add_left count _) _).trans
    (Mixed.pin_size_arith big hL (n.trans raw) hE hB size)

/-- Keep the large exponents symbolic: it is the logarithm of the word
    count which determines the bit size of the empirical distribution. -/
lemma log_words {X Y n a b : ℕ} (len : n ≤ X^b) (size : X ≤ Y^a) (pos : a*b ≠ 0) :
    Nat.log 2 n ≤ (a*b)*Y := by
  by_cases h : n = 0
  · simp [h]
  refine (Nat.log_lt_of_lt_pow h ?_).le
  calc n ≤ (Y^a)^b := len.trans (Nat.pow_le_pow_left size b)
    _ = Y^(a*b) := (pow_mul _ _ _).symm
    _ < (2^Y)^(a*b) := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
    _ = 2^((a*b)*Y) := by rw [← pow_mul,mul_comm Y]

/-- A family call has to retrieve the monomial list, thresholds, orders,
    both certificate arrays and the enumerated pattern order. -/
def loaded {α : Type} (n : ℕ) (r : Counted α) : Counted α := ⟨r.val,10*n + r.cost⟩

lemma loaded_bound {Y H a r : ℕ} (h : 2 ≤ Y) (p : 4 ≤ a) (cost : r ≤ Y^a) :
    10*H + r ≤ (H+1)*Y^a := by
  have ten : 10 ≤ Y^a := (show 10 ≤ 2^4 by decide).trans
    ((Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by omega) p))
  have fee := Nat.mul_le_mul_left H ten
  rw [Nat.add_mul H 1,one_mul]
  omega

end ThresholdCounting.Certified.Succinct
