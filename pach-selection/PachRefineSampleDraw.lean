module

public import PachRefineSampleBill
public import PachRefineSampleTilt
public import PachRefineShift

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix MeasureTheory WithLp Real
attribute [local instance] Stable.fin Stable.ne
variable {d : ℕ} {Ω : Fin d → Type} [∀ i, Fintype (Ω i)]
  {X : ∀ i, Ω i → Vec d} {p : ∀ i, Ω i → ℝ} {r : ℝ}
  (P : ∀ i, Pack (X i) (p i) r)
  {s : Fin d → ℝ} {a b α W E : ℝ}

omit [∀ i, Fintype (Ω i)] in
lemma rescale_norm (unit : ∀ i j, ‖toLp 2 (X i j)‖ = 1) (scale : ∀ i, 0 < s i)
    (J : (∀ l, Ω l)) (i : Fin d) : ‖toLp 2 (matrix (capRescale X s) J i)‖ = (s i)⁻¹ := by
  change ‖toLp 2 ((s i)⁻¹ • X i (J i))‖ = _
  rw [toLp_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (scale i)).le,unit,mul_one]

def shiftedPrice (d : ℕ) (a b : ℝ) (i : Fin d) := shiftCost (volume.real (domain i b a)) d

def tubes (s : Fin d → ℝ) (W : ℝ) (i : Fin d) (l : (P i).I) := envelope ((P i).A l) r (s i) W

lemma build_draw (unit : ∀ i j, ‖toLp 2 (X i j)‖ = 1)
    (n : ℕ) (hd : 4 ≤ (d:ℝ)) (hb : 0 < b) (gap : b < a) (cap : a ≤ 1)
    (large : 2 ≤ r*d) (small : r ≤ 1) (scale : ∀ i, 0 < s i) (upper : ∀ i, s i ≤ 2)
    (row : ∀ i, (s i)⁻¹ ≤ (d:ℝ)) (energy : ∑ i, ((s i)⁻¹)^2 ≤ E)
    (paid : 4*(d:ℝ)^13 ≤ 2^n) (hw : 0 ≤ W) (size : 4*budget n d a E ≤ W*(r^2/d)) (α : ℝ) :
    Nonempty (Sampling P s a b ((d:ℝ)^(-3:ℤ)) α (fun i => domain i b a)
      (shiftedPrice d a b) (tubes P s W)) := by
  have dp : 0 < (d:ℝ) := by linarith
  have rp : 0 < r := pos_of_mul_pos_left (by linarith : 0 < r*d) dp.le
  refine ⟨⟨fun J i => Classical.choice ?_⟩⟩
  let D := matrix (capRescale X s) J
  have low : ∀ j, ‖toLp 2 (D j)‖ ≤ (d:ℝ) := fun j => (rescale_norm unit scale J j).trans_le (row j)
  have mass : ∑ j, ‖toLp 2 (D j)‖^2 ≤ E := by simpa only [D,rescale_norm unit scale] using energy
  refine choose_law (X:=toLp 2 (X i (J i))) (P i).A (fun A => envelope A r (s i) W)
    (fun l => (P i).ν l (J i)) rp (fun l => (P i).support l (J i))
    (fun A => (envelope_compact A _ _ _).measurableSet) D (capRescale X s i) (p i) a b α
    slice_compact (by unfold shiftedPrice shiftCost; positivity) ?_
  intro Y near
  obtain ⟨μ,hp,supp,mean,density⟩ := shift_law D i n hd hb gap cap large small
    ⟨(scale i).le,upper i⟩ low mass paid near
  refine ⟨μ,hp,?_,mean,density⟩
  filter_upwards [supp] with z hz
  refine ⟨hz.1,?_⟩
  change toLp 2 ((s i)⁻¹ • X i (J i)) - lightRows D i z ∈ _
  rw [toLp_smul]
  refine envelope_mem rp (scale i) hw near hz.2.1 ?_
  rw [norm_smul,Real.norm_of_nonneg (scale i).le,mul_pow]
  have square : (s i)^2 ≤ 4 := by nlinarith only [scale i,upper i]
  exact (mul_le_mul_of_nonneg_right square (sq_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left hz.2.2 (by norm_num)).trans size)

end PachSelection.Refine
