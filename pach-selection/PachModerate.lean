module

public import PachFacetStar
public import PachFacetSimplex

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

variable {ι : Type} [DecidableEq ι]

/-- Entries above the diagonal in order `i,j,k,l`. -/
def triangle (i j k l : ι) (r w b c d : ℝ) (p q : ι) :=
  if p = i then (if q = j then -r else if q = k then -w else if q = l then -b else 0)
  else if p = j then (if q = k then w else if q = l then -c else 0)
  else if p = k ∧ q = l then -d else 0

def adverse (i j k l : ι) (r w b c d : ℝ) : ArrayOn ι := fun p q =>
  if p = q then 1 else triangle i j k l r w b c d p q + triangle i j k l r w b c d q p

lemma adverse_symm (i j k l : ι) (r w b c d : ℝ) (p q : ι) :
    adverse i j k l r w b c d p q = adverse i j k l r w b c d q p := by
  by_cases h : p = q
  · subst q; rfl
  · simp [adverse, h, Ne.symm h, add_comm]

lemma adverse_entries {i j k l : ι} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hl : l ∉ ({i,j,k} : Finset ι)) (r w b c d : ℝ) :
    let A := adverse i j k l r w b c d
    A i j = -r ∧ A i k = -w ∧ A j k = w ∧ A i l = -b ∧ A j l = -c ∧ A k l = -d := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  simp [adverse, triangle, hij, hij.symm, hki, hki.symm, hkj, hkj.symm, hl.1, hl.2.1, hl.2.2,
    Ne.symm hl.1, Ne.symm hl.2.1, Ne.symm hl.2.2]

lemma adverse_positive {i j k l : ι} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hl : l ∉ ({i,j,k} : Finset ι)) {m r w b c d : ℝ} (hm : m ≤ 0.275) (hr : r ≤ m)
    (hw : 0 ≤ w) (hwr : w ≤ r) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m) (hs : b+c+d = 0) :
    Positive {i,j,k,l} (adverse i j k l r w b c d) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := adverse_entries hij hki hkj hl r w b c d
  exact star_positive hij hki hkj hl (adverse_symm i j k l r w b c d) (by simp [adverse])
    hm hr hw hwr hb hc hd hs h₁ h₂ h₃ h₄ h₅ h₆

end PachSelection.Orthant

namespace PachSelection.FacetSimplex
open Finset Orthant FacetWeights
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- Reduction from an actual moderate-correlation simplex to the adverse
four-parameter family; the chosen pivot and star are part of the conclusion. -/
theorem moderate_reduction (hP : Plackett ι) (hn : 3 ≤ n) (hm : T.weights.M ≤ 0.275) :
    ∃ (i j k l : ι) (a b c d : ℝ), i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ l ∉ ({i,j,k} : Finset ι) ∧
      0 ≤ a ∧ a ≤ T.weights.M ∧ b ≤ T.weights.M ∧ c ≤ T.weights.M ∧ d ≤ T.weights.M ∧ b+c+d = 0 ∧
      T.weights.angle {i,j,k,l} ≤ probability {i,j,k,l} (adverse i j k l T.weights.M a b c d) := by
  let F := T.weights
  obtain ⟨i,j,k,l,hij,hki,hkj,hl,he,habs,hs⟩ := F.selected_star (by omega) hm
  let a := F.x i k
  let c := F.x j l
  let d := F.x k l
  let b := -(c+d)
  have ha : 0 ≤ a := (abs_nonneg _).trans habs
  have ha' : a ≤ F.M := edge_le F.x hki.symm
  have hb : b ≤ F.x i l := by unfold b c d; linarith only [hs]
  have hsum : b+c+d = 0 := by unfold b; ring
  have hd : l ≠ i ∧ l ≠ j ∧ l ≠ k := by simpa only [mem_insert, mem_singleton, not_or] using hl
  have h₁ : b ≤ F.M := hb.trans (edge_le F.x (Ne.symm hd.1))
  have h₂ : c ≤ F.M := edge_le F.x (Ne.symm hd.2.1)
  have h₃ : d ≤ F.M := edge_le F.x (Ne.symm hd.2.2)
  refine ⟨i,j,k,l,a,b,c,d,hij,hki,hkj,hl,ha,ha',h₁,h₂,h₃,hsum,?_⟩
  have hp := adverse_positive hij hki hkj hl hm le_rfl ha ha' h₁ h₂ h₃ hsum
  have hcard : ({i,j,k,l} : Finset ι).card = 4 := by
    simp [hij,hki.symm,hkj.symm,Ne.symm hd.1,Ne.symm hd.2.1,Ne.symm hd.2.2]
  have hg : Positive {i,j,k,l} F.covariance := T.gram_positive _ (by omega)
  apply probability_mono hP hg hp (by simp [covariance, adverse])
  let A := adverse i j k l F.M a b c d
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := adverse_entries hij hki hkj hl F.M a b c d
  have hx₁ : F.covariance i j ≤ adverse i j k l F.M a b c d i j := by rw [e₁, covariance, ite_eq_right hij, he]
  have hx₂ : F.covariance i k ≤ adverse i j k l F.M a b c d i k := by rw [e₂, covariance, ite_eq_right hki.symm]
  have hx₃ : F.covariance j k ≤ adverse i j k l F.M a b c d j k := by
    rw [e₃, covariance, ite_eq_right hkj.symm]; exact neg_le_abs _ |>.trans habs
  have hx₄ : F.covariance i l ≤ adverse i j k l F.M a b c d i l := by
    rw [e₄, covariance, ite_eq_right (Ne.symm hd.1)]; exact neg_le_neg hb
  have hx₅ : F.covariance j l ≤ adverse i j k l F.M a b c d j l := by
    rw [e₅, covariance, ite_eq_right (Ne.symm hd.2.1)]
  have hx₆ : F.covariance k l ≤ adverse i j k l F.M a b c d k l := by
    rw [e₆, covariance, ite_eq_right (Ne.symm hd.2.2)]
  have rev (p q : ι) (h : F.covariance p q ≤ A p q) : F.covariance q p ≤ A q p := by
    rw [F.covariance_symm q p, show A q p = A p q from adverse_symm _ _ _ _ _ _ _ _ _ _ _]
    exact h
  have diag_le (p : ι) : F.covariance p p ≤ A p p := by simp [covariance, A, adverse]
  intro p hₚ q hq
  simp only [mem_insert, mem_singleton] at hₚ hq
  rcases hₚ with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    first | exact diag_le _ | assumption | apply rev; assumption

end PachSelection.FacetSimplex
