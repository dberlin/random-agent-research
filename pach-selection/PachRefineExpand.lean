module

public import PachRefineOrder

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix
open scoped MatrixOrder
variable {d : ℕ} {κ : Fin d → Type*} [∀ i, Fintype (κ i)]

lemma expand {Q : ∀ i, κ i → Mat d} (psd : ∀ i j, (Q i j).PosSemidef) (p : ∀ i, κ i → ℝ) :
    mixed (average Q p) = ∑ J : ∀ i, κ i, (∏ i, p i (J i))*mixed (fun i => Q i (J i)) := by
  classical
  choose v eq using fun i j => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (psd i j).nonneg
  have split (i) (j : κ i) : Q i j = ∑ k, vecMulVec (v i j k) (v i j k) := by
    rw [eq i j]
    ext a b
    simp [Matrix.sum_apply,Matrix.mul_apply,star_eq_conjTranspose,vecMulVec_apply]
  let V : ∀ i, κ i × Fin d → Vec d := fun i w => v i w.1 w.2
  let w : ∀ i, κ i × Fin d → ℝ := fun i t => p i t.1
  have full : average Q p = rowMoment w V := by
    funext i
    simp only [average,split,Finset.smul_sum,rowMoment,Fintype.sum_prod_type,V,w]
  have cell (J : ∀ i, κ i) : mixed (fun i => Q i (J i)) =
      ∑ K : Fin d → Fin d, (Matrix.of fun i => v i (J i) (K i)).det^2 := by
    have e : (fun i => Q i (J i)) = rowMoment (fun _ _ => 1) (fun i k => v i (J i) k) := by
      funext i
      simp only [rowMoment,one_smul,split]
    rw [mixed,e,momentPencil_coefficient]
    simp
  simp only [cell,Finset.mul_sum]
  rw [mixed,full,momentPencil_coefficient]
  let F (t : (∀ i, κ i) × (Fin d → Fin d)) :=
    (∏ i, p i (t.1 i)) * (Matrix.of fun i => v i (t.1 i) (t.2 i)).det^2
  let e : (∀ i, κ i × Fin d) ≃ (∀ i, κ i) × (Fin d → Fin d) :=
    ⟨fun J => (fun i => (J i).1,fun i => (J i).2),fun h i => (h.1 i,h.2 i),fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.sum_equiv e _ F fun _ => rfl).trans (Fintype.sum_prod_type F)

lemma linear_one (A : Fin d → Mat d) (psd : ∀ j, (A j).PosSemidef) (i : Fin d)
    (U : Fin d → Mat d) (hu : ∀ j, (U j).PosSemidef) (eq : A i = ∑ j, U j) :
    mixed A = ∑ j, mixed (Function.update A i (U j)) := by
  let D := fun k j => if k = i then U j else A k
  let w := fun k j : Fin d => if k = i then (1:ℝ) else if j = i then 1 else 0
  have pos (k j) : (D k j).PosSemidef := by
    unfold D
    split
    · exact hu j
    exact psd k
  have id : average D w = A := by
    funext k
    by_cases h : k = i
    · subst k; simpa [average,D,w] using eq.symm
    simp [average,D,w,h,ite_smul]
  have rep (J : Fin d → Fin d) : (fun k => D k (J k)) = Function.update A i (U (J i)) := by
    funext k
    by_cases h : k = i <;> simp [D,h]
  have h := expand pos w
  rw [id] at h
  simp_rw [rep] at h
  rw [h]
  let f (j) := mixed (Function.update A i (U j))
  let g (k j : Fin d) := w k j * if k = i then f j else 1
  have prod (J : Fin d → Fin d) : (∏ k, w k (J k))*f (J i) = ∏ k, g k (J k) := by
    unfold g
    rw [prod_mul_distrib]
    simp
  have row (k) : ∑ j, g k j = if k = i then ∑ j, f j else 1 := by
    by_cases e : k = i <;> simp [g,w,e]
  have major : (∑ J : Fin d → Fin d, ∏ k, g k (J k)) = ∏ k, ∑ j, g k j := by
    rw [prod_univ_sum,Fintype.piFinset_univ]
  refine (sum_congr rfl fun J _ => prod J).trans (major.trans ?_)
  simp [row,f]

end PachSelection.Refine
