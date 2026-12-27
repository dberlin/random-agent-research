module

public import RationalRoster
public import SelectionWidth

@[expose] public section

namespace ThresholdCounting

namespace SampleWidth

variable {m k q b : ℕ}

def price (k q : ℕ) :=
  (Nat.log 2 k + 1) + (Nat.log 2 (32*(k+1)^2) + 1) + (Nat.log 2 q + 1)

/-- Bound the dividend and shifted quotient before the final reduction.
Only the period's bit bound enters; the period need not be small. -/
theorem operands (size : m ≤ 2^b) (i : Fin k) (j : Fin (primeAt i)) (a : Fin q) :
    m * j.val ≤ 2^b * (32*(k+1)^2) ∧ m * j.val / primeAt i + a.val < 2^b + q ∧
    scalarBits ((k : ℚ)⁻¹ * (primeAt i : ℚ)⁻¹ * (q : ℚ)⁻¹) ≤ 2*(price k q + 1) := by
  have hp := prime_bound i
  have hw := (Fits.digits (primeAt i)).weaken (Nat.add_le_add_right
    (Nat.log_mono_right (b := 2) hp) 1)
  refine ⟨Nat.mul_le_mul size (j.isLt.le.trans hp),?_,
    (((Fits.digits k).inv.mul hw.inv).mul (Fits.digits q).inv).bits⟩
  have le : m * j.val / primeAt i ≤ m := by
    have pos : 0 < primeAt i := Nat.zero_lt_of_lt j.isLt
    exact (Nat.div_le_div_right (Nat.mul_le_mul_left m j.isLt.le)).trans_eq
      (Nat.mul_div_cancel _ pos)
  exact Nat.add_lt_add_of_le_of_lt (le.trans size) a.isLt

theorem occurrence (hm : 0 < m) (v : Fin m × ℚ) (hv : v ∈ samplingList hm k q) :
    scalarBits v.2 ≤ 2*(price k q + 1) := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hv
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hj
  exact (operands (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le i j a).2.2

end SampleWidth

namespace ProductPanel
variable {K : Type} [DecidableEq K] [Fintype K] {b : K → ℕ}

/-- The singleton-period shortcut and the actual prime grid have the
same width bound, even before merging coincident indices. -/
theorem raw_width (p : Box b) (ε : ℚ) (v : Fin (volume p) × ℚ) (hv : v ∈ raw p ε) :
    let k := primeCount (∑ i, b i) (accuracy b ε)
    let q := shiftCount (accuracy b ε)
    v.1.val < 2^(∑ i, b i) ∧ 0 < v.2 ∧ scalarBits v.2 ≤ 2*(SampleWidth.price k q + 1) := by
  refine ⟨v.1.isLt.trans_le (volume_bound p),raw_pos p ε v hv,?_⟩
  rw [raw] at hv
  split at hv
  · obtain rfl := List.mem_singleton.mp hv
    exact (Fits.one.weaken (Nat.zero_le _)).bits
  · rw [cyclicList_eq,panelBias_cast] at hv
    exact SampleWidth.occurrence (volume_pos p) _ hv

end ProductPanel
end ThresholdCounting
