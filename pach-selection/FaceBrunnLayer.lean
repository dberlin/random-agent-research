module

public import FaceBrunnSlice

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.PlanarBM
open MeasureTheory Set Real
open scoped ENNReal Pointwise

variable {A B C : Region} {a b m t : ℝ}

def level (A : Region) (m t : ℝ) := {x : ℝ | t < length A x/m}

def width (A : Region) (m t : ℝ) := volume.real (level A m t)

def Mix (A B C : Region) (a b : ℝ) := ∀ x ∈ A, ∀ y ∈ B, a • x+b • y ∈ C

lemma width_integral (hA : IsCompact A) (hm : 0 < m) :
    (∫ t in Ioi (0:ℝ), width A m t) = volume.real A/m := by
  have hi := (length_integral hA).1.div_const m
  have h : 0 ≤ᵐ[volume] fun x => length A x/m := .of_forall fun _ => div_nonneg measureReal_nonneg hm.le
  exact (hi.integral_eq_integral_meas_lt h).symm.trans (by rw [integral_div,(length_integral hA).2])

lemma width_int (hA : IsCompact A) (h : 0 < volume.real A) (hm : 0 < m) :
    IntegrableOn (width A m) (Ioi (0:ℝ)) volume :=
  Integrable.of_integral_ne_zero ((width_integral hA hm).trans_ne (div_pos h hm).ne')

lemma level_meas (hA : IsCompact A) (m t : ℝ) : MeasurableSet (level A m t) :=
  measurableSet_lt measurable_const ((length_meas hA).div_const m)

lemma level_finite (hA : IsCompact A) (m : ℝ) (ht : 0 < t) : volume (level A m t) ≠ ∞ :=
  (Integrable.measure_gt_lt_top ((length_integral hA).1.div_const m) ht).ne

lemma level_nonempty (hA : IsCompact A) (hp : 0 < volume.real A) (ht : t < 1) :
    (level A (peak A) t).Nonempty := by
  have ha := peak_pos hA hp
  have he : t*peak A < peak A := mul_lt_of_lt_one_left ha ht
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := exists_lt_of_lt_csSup (s := range (length A)) (range_nonempty _) he
  exact ⟨x,(lt_div_iff₀ ha).mpr hx⟩

lemma width_zero (hA : IsCompact A) (hp : 0 < volume.real A) (ht : 1 ≤ t) :
    width A (peak A) t = 0 := by
  have he : level A (peak A) t = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact ((div_le_one (peak_pos hA hp)).mpr (length_le hA x)).not_gt (ht.trans_lt hx)
  simp [width,he]

lemma Mix.level (h : Mix A B C a b) (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (pa : 0 < peak A) (pb : 0 < peak B) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (x : ℝ) (hx : x ∈ PlanarBM.level A (peak A) t) (y : ℝ) (hy : y ∈ PlanarBM.level B (peak B) t) :
    a*x+b*y ∈ PlanarBM.level C (a*peak A+b*peak B) t := by
  have h₁ := (lt_div_iff₀ pa).mp hx
  have h₂ := (lt_div_iff₀ pb).mp hy
  have h₃ := compact_line (fiber_compact hA x) (fiber_compact hB y)
    (fiber_compact hC (a*x+b*y)).measure_lt_top.ne
    (fiber_nonempty ((mul_pos ht pa).trans h₁)) (fiber_nonempty ((mul_pos ht pb).trans h₂))
    ha hb (fun u hu v hv => h (x,u) hu (y,v) hv)
  change a*length A x+b*length B y ≤ length C (a*x+b*y) at h₃
  apply (lt_div_iff₀ (add_pos (mul_pos ha pa) (mul_pos hb pb))).mpr
  linarith only [h₃,mul_lt_mul_of_pos_left h₁ ha,mul_lt_mul_of_pos_left h₂ hb]

lemma Mix.width (h : Mix A B C a b) (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (pa : 0 < volume.real A) (pb : 0 < volume.real B) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b = 1) (ht : 0 < t) :
    a*PlanarBM.width A (peak A) t+b*PlanarBM.width B (peak B) t ≤ PlanarBM.width C (a*peak A+b*peak B) t := by
  rcases lt_or_ge t 1 with h₀|h₀
  · exact line_sum (level_meas hA _ t) (level_meas hB _ t) (level_finite hA _ ht) (level_finite hB _ ht)
      (level_finite hC _ ht) (level_nonempty hA pa h₀) (level_nonempty hB pb h₀) ha hb hab
      (h.level hA hB hC (peak_pos hA pa) (peak_pos hB pb) ha hb ht)
  rw [width_zero hA pa h₀,width_zero hB pb h₀,mul_zero,mul_zero,add_zero]
  exact measureReal_nonneg

end PachSelection.Orthant.PlanarBM
