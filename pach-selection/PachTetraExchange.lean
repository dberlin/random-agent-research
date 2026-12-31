module

public import PachOppositeEdges

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Finset Orthant
variable {t : ℝ} {u : Frame} {i j k l : Index}

def matching (i j : Index) : Table := fun a b =>
  if (a = i ∨ a = j) ↔ (b = i ∨ b = j) then 1 else 0

lemma matching_symm (i j a b : Index) : matching i j a b = matching i j b a := by
  unfold matching
  split_ifs <;> first | rfl | tauto

private lemma one_pair {A B C : Prop} [Decidable A] [Decidable B] [Decidable C]
    (hn : ¬(A ∧ B ∧ C)) (hp : ¬(¬A ∧ ¬B ∧ ¬C)) :
    (if A ↔ B then (1:ℝ) else 0) + (if A ↔ C then 1 else 0) +
      (if B ↔ C then 1 else 0) = 1 := by
  by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;> simp_all

private lemma triple_subset {a b c : Index} {s : Finset Index}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : ({a,b,c} : Finset Index) ⊆ s := by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

lemma matching_perimeter (hij : i ≠ j) (k : Index) : perimeterSum (matching i j) k = 1 := by
  let s : Finset Index := {i,j}
  let a := k.succAbove 0
  let b := k.succAbove 1
  let c := k.succAbove 2
  have hs : s.card = 2 := by simp [s,hij]
  have h : Function.Injective k.succAbove := Fin.succAbove_right_injective
  have hc : ({a,b,c} : Finset Index).card = 3 := by simp [a,b,c,h.eq_iff]
  have h₁ : ¬(a ∈ s ∧ b ∈ s ∧ c ∈ s) := by
    rintro ⟨ha,hb,hc'⟩
    have hle := card_le_card (triple_subset ha hb hc')
    omega
  have h₂ : ¬(a ∉ s ∧ b ∉ s ∧ c ∉ s) := by
    rintro ⟨ha,hb,hc'⟩
    have hle := card_le_card (triple_subset (mem_compl.mpr ha) (mem_compl.mpr hb) (mem_compl.mpr hc'))
    rw [card_compl,Fintype.card_fin] at hle
    omega
  simp only [s,mem_insert,mem_singleton] at h₁ h₂
  change matching i j a b + matching i j a c + matching i j b c = 1
  exact one_pair h₁ h₂

lemma theta_exchange (hP : Plackett Index) (hm : Minimizes t u) (hu : LinearIndependent ℝ u)
    (p : Paired i j k l) : theta (gram u) i j ≤ theta (gram u) i k := by
  let d : Table := fun a b => matching i j a b - matching i k a b
  have hs (a b : Index) : d a b = d b a := by
    unfold d; rw [matching_symm i j,matching_symm i k]
  have hp (a : Index) : perimeterSum d a = 0 := by
    have h₁ := matching_perimeter p.ij a
    have h₂ := matching_perimeter p.ki.symm a
    unfold perimeterSum at h₁ h₂ ⊢
    unfold d
    linarith only [h₁,h₂]
  have h := stationary hP hm hu hs (fun a _ => (hp a).le)
  have p₂ : Paired i k j l := ⟨p.ki.symm,p.ij.symm,p.kj.symm,p.li,p.kl.symm,p.lj.symm⟩
  rw [score_expand hu p hs,← opposite_theta hP hm hu p,← opposite_theta hP hm hu p₂] at h
  simp [d,matching,p.ij,p.ij.symm,p.ki,p.ki.symm,p.kj,p.kj.symm,p.li,p.lj,p.kl.symm] at h
  linarith only [h]

lemma theta_row (hP : Plackett Index) (hm : Minimizes t u) (hu : LinearIndependent ℝ u)
    (hij : i ≠ j) (hik : i ≠ k) : theta (gram u) i j = theta (gram u) i k := by
  by_cases hjk : j=k
  · subst k; rfl
  obtain ⟨l,hl⟩ : ∃ l : Index, l ∉ ({i,j,k} : Finset Index) := by
    by_contra! he
    have hs : ({i,j,k} : Finset Index) = univ := eq_univ_iff_forall.mpr he
    have hc := congrArg Finset.card hs
    simp [hij,hik,hjk] at hc
  simp only [mem_insert,mem_singleton,not_or] at hl
  exact le_antisymm (theta_exchange hP hm hu ⟨hij,hik.symm,Ne.symm hjk,hl.1,hl.2.1,Ne.symm hl.2.2⟩)
    (theta_exchange hP hm hu ⟨hik,hij.symm,hjk,hl.1,hl.2.2,Ne.symm hl.2.1⟩)

end PachSelection.Spherical.Tetra
