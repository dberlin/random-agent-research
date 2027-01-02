module

public import AngularRootCut
public import AngularRootTensor
public import SphericalCovering
import all SphericalCovering

@[expose] public section
namespace SphericalCovering
open AngularLoss AngularRoot.Cell Real Module

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] {v : ι → E} {r : ℝ} {n : ℕ}

/-- An angular test can be used locally without filling in the chart table or
providing angular tests at any other radius. -/
theorem UnitCapCover.angular_strict (hc : UnitCapCover v r) (hd : finrank ℝ E = n)
    (hn : 41 ≤ n) (hr : r ∈ Set.Ioo 0 (π / 2)) {b : Band}
    (hb : b.Covers n (capParameter n r)) (h : AngularInputs n (capParameter n r) b) :
    regularPrice n (capParameter n r) < Fintype.card ι := by
  have hi := has_site hc hd (by omega)
  by_contra! hfail
  obtain ⟨B,_,hu,hs,hne,hbad⟩ := hc.local_witness hd hn hr (by linarith [hb.bounds.2.1]) hfail
  exact hbad.not_gt (h.strict hb hs rfl hu hne)

theorem UnitCapCover.strict_of_root_table (hc : UnitCapCover v r) (hd : finrank ℝ E = 46)
    (hr : r ∈ Set.Ioo 0 (π / 2)) (hk : capParameter 46 r = 6.5)
    {dt dx : ℕ} {a : Tables dt dx} (hf : a.Fits) (ht : ∀ b, a.Checked b) :
    regularPrice 46 (capParameter 46 r) < Fintype.card ι := by
  apply hc.angular_strict hd (by decide) hr (b := .initial)
  · rw [hk]
    norm_num [Band.Covers, Band.row]
  · rw [hk]
    exact of_controls (Tables.controls hf ht)

end SphericalCovering
