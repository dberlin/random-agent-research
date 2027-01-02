module

public import SphericalCovering

@[expose] public section
namespace SphericalCovering
open Real Module

/-- A complete chart table extends to every larger cap parameter by
exterior comparison. The table includes the common boundary. -/
theorem UnitCapCover.strict_of_high_table {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {v : ι → E} {n : ℕ} {r : ℝ}
    (hc : UnitCapCover v r) (hd : finrank ℝ E = n) (hn : 101 ≤ n) (hu : n ≤ 365)
    (hr : r ∈ Set.Ioo 0 (π / 2)) (ht : ChartPartition.Table n)
    (hk : (highStart n:ℝ) ≤ capParameter n r) :
    regularPrice n (capParameter n r) < Fintype.card ι := by
  rcases le_or_gt (1000*capParameter n r) ((exteriorCut n:ℝ)*n) with h|h
  · have hl : 1 < highStart n := by unfold highStart; split_ifs <;> omega
    exact hc.chart_strict hd (by omega) hu hr (lt_of_lt_of_le (by exact_mod_cast hl) hk)
      (ht.inputs hn hu hk h)
  apply hc.small_cap_strict hd (by omega) hr
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he := (ExteriorHigh.upper_iff (by omega : 41 ≤ n)).mpr h.le
  rw [capParameter,mul_div_cancel_left₀ _ hp.ne'] at he
  linarith only [he,sin_sq_add_cos_sq r]

end SphericalCovering
