module

public import PachRefineMomentSpectral

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Finset
variable {d : ℕ}

structure Clip (C T M : Mat d) (τ : ℝ) : Prop where
  pt : T.PosDef
  pm : M.PosSemidef
  inv : T*M = 1
  upper : (1-T).PosSemidef
  smooth : (C+τ • 1-T).PosSemidef
  lower : (M-1).PosSemidef
  cap : (τ⁻¹ • (1:Mat d)-M).PosSemidef
  ellipsoid : (1+C⁻¹-M).PosSemidef

theorem exists_clip {C : Mat d} (pos : C.PosDef) {τ : ℝ} (tp : 0 < τ) (tu : τ ≤ 1) :
    ∃ T M : Mat d, Clip C T M τ := by
  let c := Chart.ofPos pos
  let f := fun i => min 1 (max τ (c.e i))
  let g := fun i => (f i)⁻¹
  have low (i) : τ ≤ f i := le_min tu (le_max_left _ _)
  have fp (i) := tp.trans_le (low i)
  have unit (i) : f i ≤ 1 := min_le_left _ _
  have smooth (i) : f i ≤ c.e i+τ := (min_le_right _ _).trans (max_le
    (le_add_of_nonneg_left (c.positive i).le) (le_add_of_nonneg_right tp.le))
  have gp (i) : 0 < g i := inv_pos.mpr (fp i)
  have lower (i) : 1 ≤ g i := by
    simpa only [one_div,inv_one] using one_div_le_one_div_of_le (fp i) (unit i)
  have cap (i) : g i ≤ τ⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le tp (low i)
  have ell (i) : g i ≤ 1+(c.e i)⁻¹ := by
    rcases le_total 1 (max τ (c.e i)) with hi|hi
    · rw [show g i = 1 by rw [show g i = (f i)⁻¹ from rfl,show f i = 1 from min_eq_left hi,inv_one]]
      exact le_add_of_nonneg_right (inv_nonneg.mpr (c.positive i).le)
    have e : c.e i ≤ f i := by unfold f; rw [min_eq_right hi]; exact le_max_right _ _
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    simpa only [one_div] using one_div_le_one_div_of_le (c.positive i) e
  have inv : c.calcOn f * c.calcOn g = 1 := c.inverse fp
  have det := congrArg Matrix.det inv
  rw [det_mul,det_one] at det
  have nz : (c.calcOn f).det * (c.calcOn g).det ≠ 0 := by rw [det]; exact one_ne_zero
  have pt := (c.psd (f := f) (fun i => (fp i).le)).posDef_iff_det_ne_zero.mpr (left_ne_zero_of_mul nz)
  refine ⟨c.calcOn f,c.calcOn g,pt,c.psd (f := g) (fun i => (gp i).le),inv,?_,?_,?_,?_,?_⟩
  · simpa only [c.one] using c.order unit
  · have e : c.calcOn c.e = C := c.eq
    simpa only [c.add,c.const,e] using c.order smooth
  · simpa only [c.one] using c.order lower
  · simpa only [c.const] using c.order cap
  simpa only [c.add,c.one,← c.inv_eq] using c.order ell

end PachSelection.Refine
