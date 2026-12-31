module

public import PachSwapDeterminant
public import PachRayStrict
public import PachAngleReindex

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Matrix Finset MeasureTheory
variable {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ]

theorem ray_reindex (e : κ ≃ τ) (B : Matrix τ τ ℝ) : rayValue (B.submatrix e e) = rayValue B := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : τ => ℝ) e
  have hx (x : κ → ℝ) (i : κ) : E x (e i) = x i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : τ => ℝ) e x i
  have hvol : MeasurePreserving E volume volume := volume_measurePreserving_piCongrLeft (fun _ : τ => ℝ) e
  have hq (x : κ → ℝ) : x ⬝ᵥ ((B.submatrix e e) *ᵥ x) = E x ⬝ᵥ (B *ᵥ (E x)) := by
    have hv (i : κ) : ((B.submatrix e e) *ᵥ x) i = (B *ᵥ (E x)) (e i) := by
      change (∑ j, B (e i) (e j)*x j) = ∑ j, B (e i) j*E x j
      rw [← e.sum_comp (fun j => B (e i) j*E x j)]
      simp only [hx]
    unfold dotProduct
    rw [← e.sum_comp (fun i => E x i * (B *ᵥ E x) i)]
    simp only [hv,hx]
  have hm (x : κ → ℝ) : positiveMask x = positiveMask (E x) := by
    unfold positiveMask
    rw [← e.prod_comp (fun j => if 0 < E x j then (1:ℝ) else 0)]
    simp only [hx]
  rw [rayValue,rayValue,Fintype.card_congr e,det_submatrix_equiv_self,← hvol.integral_comp' (rayDensity B)]
  simp only [rayDensity,hq,hm]

/-- Only the exchanged coordinate is normalized. The remaining diagonal
terms are unchanged by the exchange. -/
def marked (p : κ) (d : κ → ℝ) (l c : ℝ) : Matrix κ κ ℝ := Matrix.of fun i j =>
  if i = p then (if j = p then 1 else c) else if j = p then c else (if i = j then d i else 0)+l

lemma marked_det (p : κ) (d : κ → ℝ) {l m c t : ℝ} (h : l-c^2 = m-t^2) :
    (marked p d l c).det = (marked p d m t).det := by
  refine det_eq_of_pivot p (by simp [marked]) (by simp [marked]) (fun i => ?_) (fun i => ?_) ?_
  · by_cases hi : i = p <;> simp [marked,hi]
  · by_cases hi : i = p <;> simp [marked,hi]
  intro i j hi hj
  simp only [marked,of_apply,ite_eq_right hi,ite_eq_right hj,ite_true]
  linarith only [h]

theorem marked_strict (p : κ) (d : κ → ℝ) {l m c t : ℝ} (h : l-c^2 = m-t^2)
    (hl : l < m) (ht : c < t) (hp : ∃ i, i ≠ p)
    (ha : 0 < rayValue (marked p d l c)) (hb : 0 < rayValue (marked p d m t)) :
    rayValue (marked p d m t) < rayValue (marked p d l c) := by
  apply ray_strict ha hb (marked_det p d h).ge
  · intro i j
    by_cases hi : i = p <;> by_cases hj : j = p <;> simp [marked,hi,hj,hl.le,ht.le]
  · obtain ⟨i,hi⟩ := hp
    exact ⟨i,p,by simpa only [marked,of_apply,ite_eq_right hi,ite_true] using ht⟩

end PachSelection.Orthant
