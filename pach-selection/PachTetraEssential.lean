module

public import PachEssentialRows
public import PachRegularVolume

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Orthant Finset Real
variable {u : Frame} {r : ℝ}

lemma regular_perimeter (hr : r ∈ Set.Icc (-(1:ℝ)/3) 1) (i : Index) :
    perimeter (regular r) i = 3*arccos r := by
  have hi : Function.Injective i.succAbove := Fin.succAbove_right_injective
  simp only [perimeter,edge,regular_gram hr,hi.eq_iff]
  norm_num
  ring

lemma regular_admissible (hr : r ∈ Set.Icc (-(1:ℝ)/3) 1) : regular r ∈ admissible (arccos r) :=
  ⟨regular_unit hr,fun i => (regular_perimeter hr i).le⟩

lemma essential_minimizer (hP : Plackett Index) (hr : r ∈ Set.Ioo (-(1:ℝ)/3) 1)
    (h : Minimizes (arccos r) u) (hp : 0 < chance univ u) : Essential u := by
  have hr' := Set.Ioo_subset_Icc_self hr
  refine ⟨hp,fun i => ?_⟩
  have h₁ := h.2 _ (regular_admissible hr')
  have h₂ := strict_deletion (regular_independent hr) i
  refine (h₁.trans_lt h₂).trans_le ?_
  have h₃ := deletion_perimeter hP (regular_unit hr') i
  rw [regular_perimeter hr' i] at h₃
  have h₄ := deletion_perimeter hP h.1.1 i
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [h₃,h₄,h.1.2 i]

lemma proper_positive (h : Essential u) (I : Finset Index) {l : Index} (hl : l ∉ I) :
    Positive I (gram u) := by
  refine ⟨fun i _ j _ => gram_symmetric _ _ _,?_⟩
  rintro v ⟨i,hi,hv⟩
  let a (j : Index) := if j ∈ I then v j else 0
  have hn : a ≠ 0 := by
    intro he
    exact hv (by simpa only [a,ite_eq_left hi,Pi.zero_apply] using congrFun he i)
  have hs : 0 < quad (gram u) a := by
    refine (quad_gram_nonneg u a).lt_of_ne ?_
    intro he
    exact (h.two_two ((quad_gram_zero u a).mp he.symm) hn).2.2 l (ite_eq_right hl)
  have row (i : Index) : (∑ j, a i * gram u i j * a j) =
      if i ∈ I then ∑ j ∈ I, v i * gram u i j * v j else 0 := by
    by_cases hi : i ∈ I
    · simp only [a,ite_eq_left hi,mul_ite,mul_zero,sum_ite_mem,univ_inter]
    · simp [a,hi]
  simpa only [quad,row,sum_ite_mem,univ_inter] using hs

lemma pair_positive (h : Essential u) {i j : Index} (hij : i ≠ j) : 0 < pairDet (gram u) i j := by
  obtain ⟨l,hl⟩ : ∃ l : Index, l ∉ ({i,j} : Finset Index) := by
    by_contra! he
    have hs : ({i,j} : Finset Index) = univ := eq_univ_iff_forall.mpr he
    have hc := congrArg Finset.card hs
    simp [hij] at hc
  exact positive_pair_det (proper_positive h _ hl) (by simp) (by simp) hij

lemma conditional_diag (h : Essential u) {i j k : Index} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) : 0 < conditional (gram u) i j k k := by
  obtain ⟨l,hl⟩ : ∃ l : Index, l ∉ ({i,j,k} : Finset Index) := by
    by_contra! he
    have hs : ({i,j,k} : Finset Index) = univ := eq_univ_iff_forall.mpr he
    have hc := congrArg Finset.card hs
    simp [hij,hki.symm,hkj.symm] at hc
  exact positive_diag_entry (conditional_positive (proper_positive h _ hl) (by simp) (by simp) hij)
    (by simp [rest,hki,hkj])

end PachSelection.Spherical.Tetra
