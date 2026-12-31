module

public import PachFacetExtension
public import PachPlackett

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

open Finset

lemma star_sq {b c d m : ℝ} (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m) (hs : b+c+d = 0) :
    b^2+c^2+d^2 ≤ 6*m^2 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc),
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hd),
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hd),
    congrArg (fun x => x^2) hs, congrArg (fun x => m*x) hs]

lemma star_quadratic {b c d r w x y z t : ℝ}
    (hr : 0 < 1-r) (hw : 0 ≤ w) (hwr : w ≤ r) (hstar : b^2+c^2+d^2 < 1-r)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    0 < x^2 + y^2 + z^2 + t^2 - 2*(r*x*y + w*x*z - w*y*z + b*x*t + c*y*t + d*z*t) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hwr) (add_nonneg (sq_nonneg (x-y)) (sq_nonneg z))
  have h₂ := mul_nonneg hw (sq_nonneg (x-y-z))
  suffices h : 0 < (1-r)*(x^2+y^2+z^2) + t^2 - 2*(b*x*t + c*y*t + d*z*t) by
    linarith only [h,h₁,h₂]
  by_cases ht : t = 0
  · subst t
    have h : 0 < x^2+y^2+z^2 := by
      rcases hne with hx | hy | hz | ht
      · positivity
      · positivity
      · positivity
      · contradiction
    simpa using mul_pos hr h
  apply pos_of_mul_pos_right _ hr.le
  linarith only [sq_nonneg ((1-r)*x-b*t), sq_nonneg ((1-r)*y-c*t), sq_nonneg ((1-r)*z-d*t),
    mul_pos (sub_pos.mpr hstar) (sq_pos_of_ne_zero ht)]

variable {ι : Type} [DecidableEq ι]

/-- The adverse comparison array is positive even on the entire homotopy
from a pure star to the triangle `r,w,-w`. -/
theorem star_positive {i j k l : ι} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hl : l ∉ ({i,j,k} : Finset ι)) {A : ArrayOn ι}
    (hs : ∀ p q, A p q = A q p) (hdiag : ∀ p, A p p = 1)
    {m r w b c d : ℝ} (hm : m ≤ 0.275) (hr : r ≤ m) (hw : 0 ≤ w) (hwr : w ≤ r)
    (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m) (hsum : b+c+d = 0)
    (hij' : A i j = -r) (hik' : A i k = -w) (hjk' : A j k = w)
    (hil' : A i l = -b) (hjl' : A j l = -c) (hkl' : A k l = -d) :
    Positive {i,j,k,l} A := by
  simp only [mem_insert, mem_singleton, not_or] at hl
  have hstar : b^2+c^2+d^2 < 1-r := by nlinarith [star_sq hb hc hd hsum]
  refine ⟨fun p _ q _ => hs p q, fun v hv => ?_⟩
  have hne : v i ≠ 0 ∨ v j ≠ 0 ∨ v k ≠ 0 ∨ v l ≠ 0 := by
    obtain ⟨p,hp,hvp⟩ := hv
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> tauto
  have h := star_quadratic (by linarith : 0 < 1-r) hw hwr hstar hne
  simp only [sum_insert (show i ∉ ({j,k,l} : Finset ι) by simp [hij, hki.symm, Ne.symm hl.1]),
    sum_insert (show j ∉ ({k,l} : Finset ι) by simp [hkj.symm, Ne.symm hl.2.1]),
    sum_insert (show k ∉ ({l} : Finset ι) by simp [Ne.symm hl.2.2]), sum_singleton,
    hs j i, hs k i, hs k j, hs l i, hs l j, hs l k, hdiag, hij', hik', hjk', hil', hjl', hkl']
  linarith only [h]

end PachSelection.Orthant
