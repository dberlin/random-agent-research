module

public import FaceStarChart
public import FaceCutProbability

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star
open Finset Spherical FacetSimplex Matrix Real MeasureTheory

variable {ι : Type} [DecidableEq ι] {i j k l : ι}

/-- The four role labels, in the order `i,j,k,l` of the model. -/
structure Distinct (i j k l : ι) : Prop where
  ij : i ≠ j
  ki : k ≠ i
  kj : k ≠ j
  li : l ≠ i
  lj : l ≠ j
  lk : l ≠ k

lemma Distinct.fresh (h : Distinct i j k l) : l ∉ ({i,j,k} : Finset ι) := by simp [h.li,h.lj,h.lk]

lemma Distinct.card (h : Distinct i j k l) : ({i,j,k,l} : Finset ι).card = 4 := by
  simp [h.ij,h.ki.symm,h.kj.symm,h.li.symm,h.lj.symm,h.lk.symm]

namespace Axes
variable {P : Model} (A : Axes P)

def triple (i j : ι) (r : ι) := if r = i then A.first else if r = j then A.second else A.third

def extRows (i j l : ι) (v : ThreeVec) (d : ℝ) (r : ι) : Fin 4 → ℝ :=
  if r = l then Fin.cons d v else Fin.cons 0 (A.triple i j r)

lemma triple_eq (h : Distinct i j k l) : A.triple i j i = A.first ∧
    A.triple i j j = A.second ∧ A.triple i j k = A.third := by
  simp [triple,h.ij.symm,h.ki,h.kj]

lemma triple_solve (h : Distinct i j k l) (f : ι → ℝ) :
    ∃ t : ThreeVec, ∀ r ∈ ({i,j,k} : Finset ι), A.triple i j r ⬝ᵥ t = f r := by
  obtain ⟨h₁,h₂,h₃⟩ := A.triple_eq h
  obtain ⟨ha,hb,hc⟩ := A.coordinates (f i) (f j) (f k)
  refine ⟨A.projection (f i) (f j) (f k),?_⟩
  intro r hr
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · rw [h₁]; exact ha
  · rw [h₂]; exact hb
  rw [h₃]; exact hc

lemma ext_solve (h : Distinct i j k l) (v : ThreeVec) {d : ℝ} (hd : 0 < d) (f : ι → ℝ) :
    ∃ t : Fin 4 → ℝ, ∀ r ∈ ({i,j,k,l} : Finset ι), A.extRows i j l v d r ⬝ᵥ t = f r := by
  obtain ⟨t,ht⟩ := A.triple_solve h f
  refine ⟨Fin.cons ((f l-v ⬝ᵥ t)/d) t,?_⟩
  intro r hr
  by_cases he : r = l
  · subst r; rw [extRows,ite_eq_left rfl,cons_dot,mul_div_cancel₀ _ hd.ne',sub_add_cancel]
  have hh : r ∈ ({i,j,k} : Finset ι) := by
    simp only [mem_insert,mem_singleton] at hr ⊢; tauto
  rw [extRows,ite_eq_right he,cons_dot,zero_mul,zero_add,ht r hh]

lemma chance_ext {n : ℕ} {i j k l : Fin (n+2)} (h : Distinct i j k l) (v : ThreeVec) (d : ℝ) :
    chance {i,j,k,l} (A.extRows i j l v d) = independentCut {i,j,k} (A.triple i j) v d := by
  have he : ({i,j,k,l} : Finset (Fin (n+2))) = insert l {i,j,k} := by ext; simp; tauto
  rw [he,chance,integrate_first (mask_integrable _ (A.extRows i j l v d))]
  unfold independentCut
  refine integral_congr_ae (.of_forall fun t => ?_)
  refine integral_congr_ae (.of_forall fun x => ?_)
  change mask (insert l {i,j,k}) (A.extRows i j l v d) (Fin.cons t x) = _
  rw [mask,prod_insert h.fresh,extRows,ite_eq_left rfl,cons_dot]
  congr 1
  apply prod_congr rfl
  intro r hr
  have hn : r ≠ l := fun e => h.fresh (e ▸ hr)
  simp only [extRows,ite_eq_right hn,cons_dot,zero_mul,zero_add]

end Axes

lemma positive_of_solve {κ : Type} [Fintype κ] {I : Finset ι} {u : ι → κ → ℝ}
    (h : ∀ f : ι → ℝ, ∃ t : κ → ℝ, ∀ r ∈ I, u r ⬝ᵥ t = f r) : Positive I (Spherical.gram u) := by
  refine ⟨fun _ _ _ _ => dotProduct_comm _ _,?_⟩
  rintro a ⟨j,hj,hn⟩
  let z := ∑ i ∈ I, a i • u i
  obtain ⟨t,ht⟩ := h (fun i => if i = j then 1 else 0)
  have he : z ⬝ᵥ t = a j := by
    unfold z
    rw [sum_dotProduct]
    refine (sum_eq_single_of_mem j hj ?_).trans ?_
    · intro i hi hij
      rw [smul_dotProduct,ht i hi,ite_eq_right hij,smul_zero]
    rw [smul_dotProduct,ht j hj,ite_eq_left rfl,smul_eq_mul,mul_one]
  have hz : z ≠ 0 := by intro h₀; rw [h₀,zero_dotProduct] at he; exact hn he.symm
  have hp : 0 < z ⬝ᵥ z := lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp hz))
  convert hp using 1
  unfold z Spherical.gram
  simp only [sum_dotProduct,dotProduct_sum,smul_dotProduct,dotProduct_smul,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [dotProduct_comm (u j) (u i)]; ring

end PachSelection.Orthant.Star
