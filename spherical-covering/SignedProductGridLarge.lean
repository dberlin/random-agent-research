module

public import SignedProductGridLarge0
public import SignedProductGridLarge1
public import SignedProductGridLarge2
public import SignedProductGridLarge3

@[expose] public section
namespace SphericalCovering.SignedProductGridLarge
open SignedGate SignedProductMoments

/-- Uniform product-law bounds for every large price row, including
arbitrarily large dimensions and the unbounded final parameter range. -/
theorem bounds {p : ℕ} {K m : ℝ} {i : Large} (g : Law p K m) (hp : 399 ≤ p)
    (hi : i ∈ Large.rows) (hl : i.k.val ≤ K) (hu : K ≤ i.u.val ∨ i.first = 100) :
    field p K m 2 0 ≤ m₂ i ∧ 0 ≤ field p K m 3 0 ∧ field p K m 4 0 ≤ 6500 ∧
      diff (1/(p:ℝ)) (S p K m) (field p K m) ≤ -(rebate i.first:ℝ)*field p K m 2 0 := by
  have w : Row p K m i := ⟨g,hp,hi,hl,hu⟩
  let x := 40000*z p K m
  have hy : x ≤ 11200 := w.region.2.2
  change Result p K m i
  rcases le_total x 2070 with h₁|h₁
  · exact check_sound w (by norm_num;exact ⟨g.z_pos.le,h₁⟩) checked0
  rcases le_total x 5082 with h₂|h₂
  · exact check_sound w (by norm_num;exact ⟨h₁,h₂⟩) checked1
  rcases le_total x 7917 with h₃|h₃
  · exact check_sound w (by norm_num;exact ⟨h₂,h₃⟩) checked2
  exact check_sound w (by norm_num;exact ⟨h₃,hy⟩) checked3

end SphericalCovering.SignedProductGridLarge
