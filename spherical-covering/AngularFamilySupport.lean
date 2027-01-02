module

public import AngularFamilyProof
public import AngularRoot

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
open AngularBands Exterior IntegerMatrix Set
open Expansion (speed)

/-! A signed Bernstein comparison on the entire rectangle. The normalized
slope 5/speed varies with K; an affine upper bound in z suffices, so the
comparison lattice has only three nonzero entries. -/

private def radialBasis := Basis.matrix 30 0 233 100
private def parameterBasis := Basis.matrix 22 (-1) 1 1

private def line (D : ℤ) : List (List ℤ) := [[-424*D],[228*D,-12*D]]

private def below (u v : List (List ℤ)) :=
  (u.zip v).all fun rows => (rows.1.zip rows.2).all fun p => decide (p.1 < 100*p.2)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem signed : below (apply₂ radialBasis parameterBasis (line den))
    (apply₂ radialBasis parameterBasis b) = true := by decide +kernel

private lemma at_zip {α : Type} {u v : List α} {f : α × α → Bool}
    (h : (u.zip v).all f = true) {i : ℕ} (hu : i < u.length) (hv : i < v.length) :
    f (u[i],v[i]) = true := by
  have hi : i < (u.zip v).length := by rw [List.length_zip]; exact lt_min hu hv
  simpa only [List.getElem_zip] using List.all_eq_true.mp h _ (List.getElem_mem hi)

private lemma compare_controls {T X : Basis} {dt dx : ℕ} {t : ℝ} {D : ℤ}
    {u v : List (List ℤ)} (ht : T.Valid dt 0 t) (hx : X.Valid dx (-1) 1) (hd : 0 < D)
    (h : below (apply₂ T X u) (apply₂ T X v) = true) (p : Fin (dt+1) × Fin (dx+1)) :
    Transform.controls dt dx t (-1) 1 (coeff₂ D u) p <
      100 * Transform.controls dt dx t (-1) 1 (coeff₂ D v) p := by
  have hi : p.1.val < T.rows.length := by rw [ht.length]; exact p.1.isLt
  have len (q : List (List ℤ)) : p.1.val < (apply₂ T X q).length := by
    rw [length_apply₂]; exact hi
  have width (q : List (List ℤ)) : p.2.val < ((apply₂ T X q)[p.1.val]'(len q)).length := by
    have he := width_apply₂ T X q hi
    rw [List.getElem?_eq_getElem (len q),Option.getD_some,hx.length] at he
    rw [he]; exact p.2.isLt
  have row := at_zip h (len u) (len v)
  have entry := of_decide_eq_true (at_zip row (width u) (width v))
  have hs : 0 < (IntegerMatrix.scale T X D:ℝ) := by exact_mod_cast scale_pos ht hx hd
  rw [← apply₂_eq ht hx D u p,← apply₂_eq ht hx D v p,← mul_div_assoc,
    div_lt_div_iff_of_pos_right hs]
  simp only [List.getElem?_eq_getElem (len _),Option.getD_some,List.getElem?_eq_getElem (width _)]
  exact_mod_cast entry

private lemma line_eval {D : ℤ} (hd : 0 < D) (r z : ℝ) :
    Transform.eval 30 22 (coeff₂ D (line D)) r z = -424 + (228-12*z)*r := by
  have hd' : (D:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold Transform.eval
  rw [Finset.sum_range_succ' (n := 30),Finset.sum_range_succ' (n := 29)]
  simp [Finset.sum_range_succ' (n := 22),Finset.sum_range_succ' (n := 21),
    coeff₂,line]
  field_simp
  ring

/-- Uniform signed lower envelope for the normalized B, retaining the
parameter dependence even where a constant radial slope would fail. -/
theorem normalized_support {r z : ℝ} (hr : r ∈ Icc (0:ℝ) 2.33) (hz : z ∈ Icc (-1:ℝ) 1) :
    (2.28-0.12*z)*r-4.24 < Transform.eval 30 22 (coeff₂ den b) r z := by
  have ht : radialBasis.Valid 30 0 2.33 := by
    simpa [radialBasis,show (2.33:ℝ) = 233/100 by norm_num] using
      Basis.matrix_valid 30 0 233 (by decide : 0 < 100)
  have hx : parameterBasis.Valid 22 (-1) 1 := by
    simpa [parameterBasis] using Basis.matrix_valid 22 (-1) 1 (by decide : 0 < 1)
  have hd : 0 < den := by decide +kernel
  have hp : (0:ℝ) < 2.33 := by norm_num
  have hs : (-1:ℝ) < 1 := by norm_num
  have h := (Transform.weights 30 22 hp hs hr hz).mean_lt (compare_controls ht hx hd signed)
  rw [BernsteinCone.Weights.mean_mul,Transform.on_box,Transform.on_box,line_eval hd] at h
  linarith only [h]

variable {K s t : ℝ}

/-- Bound √K by its tangent at 2.55². After clearing the positive
factor the remaining quadratic is concave on [6,7]. -/
private lemma slope (hk : K ∈ Icc (6:ℝ) 7) : 5 ≤ (2.28-0.12*(2*K-13))*speed 46 K := by
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) hk.1
  rw [Family.speed_eq (covers hk),← mul_div_assoc,le_div_iff₀ (by positivity)]
  norm_num
  nlinarith only [sq_nonneg (Real.sqrt K-2.55),Real.sq_sqrt hK.le,
    mul_nonneg (sub_nonneg.mpr hk.1) (sub_nonneg.mpr hk.2)]

/-- The support test with an extra 0.01 of intercept, independently of
any choice of tangent root or any diagonal or cone estimates. -/
theorem support (hk : K ∈ Icc (6:ℝ) 7) (hs : s ∈ Icc (0:ℝ) 1) :
    0.45 + 5*(s-0.938) < Diagonal.value (family.data 46 K).degree (family.data 46 K).B s := by
  have hr := Family.axis_initial (covers hk) hs
  rw [← Family.speed_mul] at hr
  rw [(values hk s).2.2]
  refine lt_of_le_of_lt ?_ (normalized_support hr (parameter hk))
  rw [← mul_assoc]
  linarith only [mul_le_mul_of_nonneg_right (slope hk) hs.1]

/-- The last three obligations of `AngularBands.Data.Checks`, with slope 5. -/
theorem support_checks (hk : K ∈ Icc (6:ℝ) 7) (ht : t ∈ SignedTangent.band 46)
    (ht₀ : 0 < t) (he : SignedTangent.H 46 t = K * SignedTangent.L 46 t) :
    0 ≤ (5:ℝ) ∧ 5 * SignedTangent.slope 46 t ≤ Band.initial.row.slopeCost ∧
    ∀ s ∈ Icc (0:ℝ) 1, Band.initial.row.intercept + 5*(s-tangentRoot 46 K t) ≤
      Diagonal.value (family.data 46 K).degree (family.data 46 K).B s := by
  have h := AngularRoot.bounds (covers hk) ht ht₀ he
  refine ⟨by norm_num,h.slope_cost (covers hk) ht (m := 5) le_rfl,?_⟩
  intro s hs
  refine le_trans ?_ (support hk hs).le
  change (44:ℝ)/100 + 5*(s-tangentRoot 46 K t) ≤ _
  linarith only [h.root]

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
