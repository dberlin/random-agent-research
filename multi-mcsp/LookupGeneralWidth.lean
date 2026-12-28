module

public import LookupBudget

@[expose] public section
noncomputable section
namespace Multi.Lookup
open Finset Classical

/-- The charge in `binaryLookup` at the shortest address length. The low decoder
    pays for exactly the block capacity, not the last batch's padding. -/
def binaryLookupBudget (k m r : ℕ) : ℕ :=
  let b := lowWidth k m
  let h := highWidth k m
  let B := 2^b
  let ℓ := batchWidth k
  let t := groups m B
  let q := groups B ℓ
  2 + t * (2 + h * 2) + B * (2 + b * 2) + q * (2^ℓ - 1) + r * t * (q + 2)

/-- For words wider than `k`, compare the charge per bit with that at `k`.
    Only the fixed part of the charge is shared, so it suffices to scale the
    error term, without rounding the leading `m*r` up to a whole word. -/
private theorem scale_width {F t q k m E R r : ℕ} (hk : 0 < k) (hR : 1 ≤ R)
    (hr : r ≤ R*k) (base : ∀ s ≤ k, k * (F + s*t*(q+2)) ≤ m*s + E) :
    k * (F + r*t*(q+2)) ≤ m*r + R*E := by
  rcases le_total r k with small | wide
  · exact (base r small).trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left E hR) _)
  apply Nat.le_of_mul_le_mul_left _ hk
  calc
    _ = k * (k*F + k*(r*t*(q+2))) := by ring
    _ ≤ k * (r*F + k*(r*t*(q+2))) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ wide) _)
    _ = r * (k * (F + k*t*(q+2))) := by ring
    _ ≤ r * (m*k + E) := Nat.mul_le_mul_left _ (base k le_rfl)
    _ = r*(m*k) + r*E := Nat.mul_add _ _ _
    _ ≤ r*(m*k) + R*k*E := Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _
    _ = _ := by ring

/-- The padded lookup estimate for words up to any positive multiple of `k`. -/
theorem dyadic_rate_general {C R k m r : ℕ} (hk : 1 < k) (hc : C ≤ k) (hR : 1 ≤ R)
    (hj : 12 * Nat.clog 2 k ≤ k) (hm : m ≤ C * 2^k) (hr : r ≤ R*k) :
    k * dyadicBudget k m r ≤ m*r + R*(48*C+60)*Nat.clog 2 k*2^k := by
  rw [Nat.mul_assoc R (48*C+60), Nat.mul_assoc R]
  unfold dyadicBudget gateBudget
  apply scale_width (by omega) hR hr
  intro s hs
  exact dyadic_rate hk hc hj hm (hs.trans (Nat.le_add_right _ _))

/-- Theorem 6's unpadded table arithmetic. No lower bound on the number of rows
    or output bits and no power-of-two assumption are needed. -/
theorem binaryLookupBudget_rate {C R k m r : ℕ} (hk : 1 < k) (hc : C ≤ k) (hR : 1 ≤ R)
    (hj : 12 * Nat.clog 2 k ≤ k) (hm : m ≤ C * 2^k) (hr : r ≤ R*k) :
    k * binaryLookupBudget k m r ≤ m*r + R*(48*C+60)*Nat.clog 2 k*2^k := by
  have he : 0 < batchWidth k := by unfold batchWidth; omega
  exact (Nat.mul_le_mul_left k (unpadded_le m r (highWidth k m) (lowWidth k m) he)).trans
    (dyadic_rate_general hk hc hR hj hm hr)

/-- An actual shortest-address binary lookup at the unpadded charge, with its
    finite general-width estimate. Unused addresses are zero by `binaryTable_unused`. -/
theorem binaryLookup_general_width {C R k m : ℕ} {D : Type} {I : Type*} [Fintype I]
    (hk : 1 < k) (hc : C ≤ k) (hR : 1 ≤ R) (hj : 12 * Nat.clog 2 k ≤ k)
    (hm : m ≤ C * 2^k) (hr : Fintype.card I ≤ R*k) :
    ∀ (pos : Fin (Nat.clog 2 m) → D) (word : Fin m → I → Bool),
      Fits (univ.image (binaryTable pos word)) (binaryLookupBudget k m (Fintype.card I)) ∧
      k * binaryLookupBudget k m (Fintype.card I) ≤
        m * Fintype.card I + R*(48*C+60)*Nat.clog 2 k*2^k := by
  have he : 0 < batchWidth k := by unfold batchWidth; omega
  rw [← (address_rounding k m).1]
  intro pos word
  exact ⟨binaryLookup pos word he, binaryLookupBudget_rate hk hc hR hj hm hr⟩

#check binaryLookupBudget_rate
#check binaryLookup_general_width
#print axioms binaryLookupBudget
#print axioms dyadic_rate_general
#print axioms binaryLookupBudget_rate
#print axioms binaryLookup_general_width
end Multi.Lookup
end
