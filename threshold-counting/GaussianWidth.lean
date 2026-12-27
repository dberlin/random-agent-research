module

public import BinarySize
public import GaussianExecute

@[expose] public section

namespace ThresholdCounting.Normal

def gridDigits (m : ℕ) := Nat.log 2 m + 1

def pointWidth (A : ℕ) := gridDigits A + (1 + gridDigits (cells A) + 0 + 1 + gridDigits A + gridDigits (cells A)) + 1

def rawWidth (A : ℕ) := (0 + (pointWidth A * 2 + 1 + (1 + gridDigits (16*A^2))) + 1) * (2*(16*A^2))

lemma midpoint_fits (A : ℕ) (j : Fin (cells A)) : Fits (midpoint A j) (pointWidth A) := by
  have hj : Fits (j.val : ℚ) (gridDigits (cells A)) :=
    Fits.nat (j.isLt.le.trans (Nat.lt_pow_succ_log_self (by decide) _).le)
  exact (Fits.digits A).neg.add ((((Fits.two.mul hj).add Fits.one).mul (Fits.digits A)).div
    (Fits.digits (cells A)))

lemma raw_fits (A : ℕ) (j : Fin (cells A)) : Fits (rawWeight A j) (rawWidth A) := by
  have h := ((midpoint_fits A j).pow 2).div Fits.two
  exact (Fits.one.add (h.div (Fits.two.mul (Fits.digits (16*A^2))))).inv.pow (2*(16*A^2))

lemma partial_weight_bits (A : ℕ) (s : Finset (Fin (cells A))) :
    scalarBits (∑ j ∈ s, rawWeight A j) ≤ 2*((rawWidth A+1)*s.card+1) :=
  (Fits.sum s _ (raw_fits A)).bits

/-- The exponent, number of cells and binary lengths are all explicit.
No assumption about a shared denominator for the raw weights is required. -/
theorem grid_bits {A : ℕ} (hA : 0 < A) (j : Fin (cells A)) :
    scalarBits ((grid hA).point j) ≤ 2*(pointWidth A+1) ∧
    scalarBits (rawWeight A j) ≤ 2*(rawWidth A+1) ∧
    scalarBits ((grid hA).weight j) ≤ 2*(rawWidth A + (rawWidth A+1)*cells A + 1) := by
  have h := Fits.sum Finset.univ _ (raw_fits A)
  rw [Finset.card_univ,Fintype.card_fin] at h
  exact ⟨(midpoint_fits A j).bits,(raw_fits A j).bits,((raw_fits A j).div h).bits⟩

lemma radius_bound {η : ℚ} (he : 0 < η) : (radius η : ℚ) < 4 / η + 1 :=
  Nat.ceil_lt_add_one (by positivity)

end ThresholdCounting.Normal
