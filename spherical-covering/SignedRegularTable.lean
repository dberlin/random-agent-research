module

public import SignedRegularCheck
public import SignedProductTable

@[expose] public section
namespace SphericalCovering.SignedRegularBoxes
open Set SignedGaussianFinite SignedGate SignedProductGrid

/-- K ≥ 18 selects precisely the rows ending at or above 72 quarters.
The row ending at 72 must be retained at the common endpoint. -/
def accepted (q : Box × ℕ) := decide (q.1.stop < 72) || pass load ⟨q.1,q.2⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem checked : (rows.zip budgets).all accepted = true := by decide +kernel

theorem prices {n : ℕ} {K : ℝ} (hn : 322 ≤ n) (hu : n ≤ 399) (hk : 18 ≤ K)
    (hkn : K < n) : SignedFiniteAssembly.Prices n K := by
  cases n with
  | zero => omega
  | succ p =>
    intro b d hd hl hi
    have he := List.all_eq_true.mp checked (b,d) hd
    have ht : ¬ b.stop < 72 := by
      have hub := hi.2
      unfold Box.u at hub
      exact not_lt.mpr (by exact_mod_cast (show (72:ℝ) ≤ b.stop by linarith))
    simp only [accepted,decide_eq_false ht,Bool.false_or] at he
    exact sound load (by omega) (by omega) hk hkn hl hi he

end SphericalCovering.SignedRegularBoxes
