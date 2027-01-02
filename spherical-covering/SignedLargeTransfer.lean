module

public import SignedLargePrice
public import SignedProductGridLarge

@[expose] public section
namespace SphericalCovering.SignedLargeTransfer
open SignedProductMoments

variable {n : ℕ} {K r : ℝ}

/-- The checked univariate cells yield polynomial moment certificates
at the self-consistent mean, uniformly over every applicable large row. -/
theorem prices (hn : 400 ≤ n) (hk : 6 ≤ K) (hu : K < n) : SignedLargeAssembly.Prices n K := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hdim : 3 < ((p+1:ℕ):ℝ) := by exact_mod_cast (by omega : 3 < p+1)
  have hp : 399 ≤ p := by omega
  obtain ⟨m,g⟩ := exists_law (show SignedRegularCone.Range p K from ⟨hdim,by linarith,hu⟩)
  intro i hi hl hh
  obtain ⟨h₂,h₃,h₄,hd⟩ := SignedProductGridLarge.bounds g hp hi hl hh
  exact SignedLargePrice.regular g hp hi hl h₂ h₃ h₄ hd

/-- No numeric certificates or auxiliary estimates remain as inputs. -/
theorem frame (hn : 400 ≤ n) (hk : 6 ≤ capParameter n r) (hu : capParameter n r < n) :
    Nonempty (FrameTest n r) :=
  SignedLargeAssembly.assemble hn hk hu (prices hn hk hu)

end SphericalCovering.SignedLargeTransfer
