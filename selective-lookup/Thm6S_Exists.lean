module

public import Thm6_Sel
public import Thm6S_Regime

/-!
# Theorem 6, products: `SelExists`

The choice of `sel` in Theorem 6 exists: for `k = k' + 2` take
`B_k = BkOf k' C_R`, `c_k = ckOf k'`, and `b₀` from `regime_ev`; then
`sel_of_regime` gives `sel` for every `b ≥ b₀`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

/-- **`SelExists`.** -/
theorem Thm6.selExists : Thm6.SelExists := by
  intro k hk CR hCR
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  obtain ⟨b₀, hb₀⟩ := Thm6S.regime_ev k' CR hCR
  refine ⟨Thm6S.BkOf k' CR, Thm6S.BkOf_pos k' CR hCR.le, Thm6S.ckOf k', Thm6S.ckOf_pos k', b₀,
    fun b hb B N rows1 rows2 coefs hG => ?_⟩
  exact Thm6S.sel_of_regime N hG (hb₀ b hb) hCR.le

end SelectiveLookup
