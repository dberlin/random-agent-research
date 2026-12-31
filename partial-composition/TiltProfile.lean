module

public import TiltClip

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt
open Finset Real
open scoped Classical
variable {I : Type} [Fintype I]

def live (w b : I → ℝ) (t : ℝ) (i : I) := active (coordS b i) (b i) (t*w i)

def shift (w b : I → ℝ) (t : ℝ) (i : I) := clip (coordS b i) (b i) (t*w i)

def scale (w b : I → ℝ) (t : ℝ) := ∏ i, gain (coordS b i) (shift w b t i)

def center (w b : I → ℝ) (t : ℝ) := ∑ i, w i * slope (coordS b i) (shift w b t i)

def spread (w b : I → ℝ) (t : ℝ) := ∑ i, w i^2 *
    (slope (coordS b i) (shift w b t i) / coordS b i - slope (coordS b i) (shift w b t i)^2)

variable {w b : I → ℝ}

omit [Fintype I] in
lemma unit (hb : ∀ i, |b i| ≤ 1) (i : I) : coordS b i ^ 2 = 1 - b i ^ 2 := by
  have h := sq_le_sq.mpr (show |b i| ≤ |(1:ℝ)| by simpa using hb i)
  exact sq_sqrt (by linarith)

omit [Fintype I] in
lemma saturated (hb : ∀ i, |b i| ≤ 1) {t : ℝ} {i : I} (h : ¬ live w b t i) :
    gain (coordS b i) (shift w b t i) = b i ∧ slope (coordS b i) (shift w b t i) = 0 :=
  inactive (sqrt_nonneg _) (unit hb i) h

theorem scale_split (hb : ∀ i, |b i| ≤ 1) (w : I → ℝ) (t : ℝ) :
    scale w b t = (∏ i : {i // live w b t i}, gain (coordS b i.val) (t*w i.val)) *
      ∏ j : {i // ¬live w b t i}, b j.val := by
  rw [scale,← Fintype.prod_subtype_mul_prod_subtype (live w b t)]
  congr 1
  · exact prod_congr rfl fun i _ => by rw [shift,clip,ite_eq_left (show active _ _ _ from i.property)]
  · exact prod_congr rfl fun i _ => (saturated hb i.property).1

theorem center_split (hb : ∀ i, |b i| ≤ 1) (w : I → ℝ) (t : ℝ) :
    center w b t = ∑ i : {i // live w b t i}, w i.val*slope (coordS b i.val) (t*w i.val) := by
  rw [center,← Fintype.sum_subtype_add_sum_subtype (live w b t)]
  refine (congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_eq_zero ?_)).trans (add_zero _)
  · intro i _
    rw [shift,clip,ite_eq_left (show active _ _ _ from i.property)]
  · intro i _
    rw [(saturated hb i.property).2,mul_zero]

theorem spread_split (hb : ∀ i, |b i| ≤ 1) (w : I → ℝ) (t : ℝ) :
    spread w b t = ∑ i : {i // live w b t i}, w i.val^2 *
      (slope (coordS b i.val) (t*w i.val) / coordS b i.val - slope (coordS b i.val) (t*w i.val)^2) := by
  rw [spread,← Fintype.sum_subtype_add_sum_subtype (live w b t)]
  refine (congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_eq_zero ?_)).trans (add_zero _)
  · intro i _
    rw [shift,clip,ite_eq_left (show active _ _ _ from i.property)]
  · intro i _
    rw [(saturated hb i.property).2,zero_div,zero_pow (by decide : 2 ≠ 0),sub_self,mul_zero]

end PartialComposition.ProductLaw.Tilt
