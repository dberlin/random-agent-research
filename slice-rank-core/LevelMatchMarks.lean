module

public import LevelMatchBudget
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
noncomputable section
namespace SliceCore.LevelMatch
open Finset Classical

variable {r v n L : ℕ}

/-- The positive axes, a weak composition of the residual weight into
those axes, and a vertex in each of the resulting groups. -/
abbrev Description (v n L : ℕ) (T : Box r) :=
  ↥(T.finsuppAntidiag (L-#T)) × (T → Fin n) × (↥(Tᶜ : Box r) → Fin v)

def assemble {T : Box r} (d : Description v n L T) : Point r v n :=
  fun i => if h : i ∈ T then .inr (d.1.val i,d.2.1 ⟨i,h⟩)
    else .inl (d.2.2 ⟨i,mem_compl.mpr h⟩)

def axes (x : Point r v n) := univ.filter fun i => 0 < level (x i)

lemma axes_assemble {T : Box r} (d : Description v n L T) : axes (assemble d) = T := by
  ext i
  rw [axes,mem_filter]
  by_cases h : i ∈ T <;> simp [assemble,h,level]

lemma assemble_injective (T : Box r) : Function.Injective (assemble (T := T) (v := v) (n := n) (L := L)) := by
  intro d e h
  have pos (i : Fin r) (hi : i ∈ T) : (d.1.val i,d.2.1 ⟨i,hi⟩) = (e.1.val i,e.2.1 ⟨i,hi⟩) := by
    have eq := congrFun h i
    simp only [assemble,dite_eq_left hi,Sum.inr.injEq] at eq
    exact eq
  refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ ?_)
  · apply Finsupp.ext
    intro i
    by_cases hi : i ∈ T
    · exact congrArg Prod.fst (pos i hi)
    · have z (a : Description v n L T) : a.1.val i = 0 := Finsupp.notMem_support_iff.mp
        (fun h' => hi ((mem_finsuppAntidiag.mp a.1.property).2 h'))
      exact (z d).trans (z e).symm
  · funext i
    exact congrArg Prod.snd (pos i.val i.property)
  · funext i
    have eq := congrFun h i.val
    simp only [assemble,dite_eq_right (mem_compl.mp i.property),Sum.inl.injEq] at eq
    exact eq

lemma weight_axes (x : Point r v n) : weight x = (∑ i ∈ axes x, (level (x i)-1)) + #(axes x) := by
  have e : weight x = ∑ i ∈ axes x, level (x i) := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    simpa [axes] using hi
  rw [e,show #(axes x) = ∑ _ ∈ axes x, (1 : ℕ) by simp,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have := (mem_filter.mp hi).2
  omega

def block (v n L : ℕ) (T : Box r) :=
  (univ : Finset (Description v n L T)).image assemble

def sides (r L : ℕ) := (univ : Finset (Box r)).filter fun T => 1 ≤ #T ∧ #T ≤ L

def marks (r v n L : ℕ) := (sides r L).biUnion (block v n L)

lemma mem_marks (hL : 0 < L) (x : Point r v n) : x ∈ marks r v n L ↔ weight x = L := by
  constructor
  · intro hx
    obtain ⟨T,hT,ht⟩ := mem_biUnion.mp hx
    obtain ⟨d,_,rfl⟩ := mem_image.mp ht
    rw [weight_axes, axes_assemble]
    have e : (∑ i ∈ T, (level (assemble d i)-1)) = L - #T := by
      refine Eq.trans (sum_congr rfl (g := fun i => d.1.val i) ?_)
        (mem_finsuppAntidiag.mp d.1.property).1
      intro i hi
      simp [assemble,hi,level]
    rw [e,Nat.sub_add_cancel (mem_filter.mp hT).2.2]
  · intro hx
    let T := axes x
    have e : (∑ i ∈ T, (level (x i)-1)) + #T = L := (weight_axes x).symm.trans hx
    have hp : 1 ≤ #T := by
      by_contra! h
      have ee := card_eq_zero.mp (show #T = 0 by omega)
      rw [ee,sum_empty,card_empty] at e
      omega
    let a := Finsupp.onFinset T (fun i => level (x i)-1) (by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,by dsimp at hi; omega⟩)
    have ha : a ∈ T.finsuppAntidiag (L - #T) := mem_finsuppAntidiag.mpr
      ⟨by change (∑ i ∈ T, (level (x i)-1)) = L - #T; omega,Finsupp.support_onFinset_subset⟩
    have pos (i : T) : ∃ z : Fin n, x i = .inr (a i,z) := by
      have h := (mem_filter.mp i.property).2
      change ∃ z : Fin n, x i = .inr (level (x i)-1,z)
      rcases hx' : x i with z | ⟨b,z⟩
      · simp [hx',level] at h
      · exact ⟨z,by simp [level]⟩
    have neg (i : ↥(Tᶜ : Box r)) : ∃ z : Fin v, x i = .inl z := by
      have h := mem_compl.mp i.property
      rcases hx' : x i with z | ⟨b,z⟩
      · exact ⟨z,rfl⟩
      · exact (h (mem_filter.mpr ⟨mem_univ _,by rw [hx',level]; omega⟩)).elim
    choose f hf using pos
    choose g hg using neg
    refine mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_univ _,hp,by omega⟩,
      mem_image.mpr ⟨(⟨a,ha⟩,f,g),mem_univ _,?_⟩⟩
    funext i
    by_cases hi : i ∈ T
    · rw [assemble,dite_eq_left hi]; exact (hf ⟨i,hi⟩).symm
    · rw [assemble,dite_eq_right hi]; exact (hg ⟨i,mem_compl.mpr hi⟩).symm

theorem mark_count (r v n L : ℕ) :
    #(marks r v n L) = ∑ j ∈ Icc 1 (min r L),
      r.choose j * (L-1).choose (j-1) * n^j * v^(r-j) := by
  have dis : Set.PairwiseDisjoint (↑(sides r L) : Set (Finset (Fin r))) (block v n L) := by
    intro T _ U _ h
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,hb⟩ := mem_image.mp hy
    exact h ((axes_assemble a).symm.trans ((congrArg axes hb).symm.trans (axes_assemble b)))
  have maps (T) (ht : T ∈ sides r L) : #T ∈ Icc 1 (min r L) := by
    obtain ⟨_,lo,hi⟩ := mem_filter.mp ht
    exact mem_Icc.mpr ⟨lo,le_min (by simpa using card_le_univ T) hi⟩
  unfold marks
  rw [card_biUnion dis,← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro j hj
  have lo := (mem_Icc.mp hj).1
  have hi := (le_min_iff.mp (mem_Icc.mp hj).2).2
  have ef : (sides r L).filter (fun T => #T = j) = (univ : Box r).powersetCard j := by
    ext T
    simp only [sides,mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
    exact ⟨And.right,fun e => ⟨e.symm ▸ And.intro lo hi,e⟩⟩
  rw [ef]
  calc
    _ = ∑ _ ∈ (univ : Box r).powersetCard j, (L-1).choose (j-1) * n^j * v^(r-j) := by
      apply sum_congr rfl
      intro T ht
      have e := (mem_powersetCard.mp ht).2
      have eq : (L-1).choose (L-j) = (L-1).choose (j-1) := by
        rw [show L-j = (L-1)-(j-1) by omega,Nat.choose_symm (by omega : j-1 ≤ L-1)]
      unfold block
      rw [card_image_of_injective _ (assemble_injective T),card_univ]
      simp only [Description,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,
        card_compl,card_finsuppAntidiag_nat_eq_choose,e,show j+(L-j)-1=L-1 by omega,eq,mul_assoc]
    _ = _ := by
      rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,mul_assoc,mul_assoc,mul_assoc]
      rfl

#check mem_marks
#print axioms mem_marks
#check mark_count
#print axioms mark_count
end SliceCore.LevelMatch
