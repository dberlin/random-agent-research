module

public import PachTetraEssential

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Real Orthant Finset
abbrev Table := ArrayOn Index

/-- Ordered complementary edges of the complete graph on four vertices. -/
structure Paired (i j k l : Index) : Prop where
  ij : i ≠ j
  ki : k ≠ i
  kj : k ≠ j
  li : l ≠ i
  lj : l ≠ j
  kl : k ≠ l

variable {i j k l : Index} {A : Table}

lemma Paired.all (h : Paired i j k l) : univ = ({i,j,k,l} : Finset Index) := by
  symm
  exact eq_univ_of_card _ (by simp [h.ij,h.ki.symm,h.kj.symm,h.li.symm,h.lj.symm,h.kl])

lemma Paired.rest (h : Paired i j k l) : Orthant.rest univ i j = {k,l} := by
  rw [Orthant.rest,h.all]
  ext a
  simp only [mem_erase,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hj,hi,ha⟩
    exact (ha.resolve_left hi).resolve_left hj
  · intro ha
    refine ⟨?_,?_,Or.inr (Or.inr ha)⟩
    · rcases ha with rfl|rfl
      · exact h.kj
      · exact h.lj
    · rcases ha with rfl|rfl
      · exact h.ki
      · exact h.li

lemma Paired.flip (h : Paired i j k l) : Paired j i k l :=
  ⟨h.ij.symm,h.kj,h.ki,h.lj,h.li,h.kl⟩

lemma Paired.swap (h : Paired i j k l) : Paired k l i j :=
  ⟨h.kl,h.ki.symm,h.li.symm,h.kj.symm,h.lj.symm,h.ij⟩

lemma complete_pair (h : i ≠ j) : ∃ k l, Paired i j k l := by
  have hc : (rest univ i j).card = 2 := by
    rw [rest,card_erase_of_mem (by simp [h.symm]),card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]
  obtain ⟨k,l,hkl,he⟩ := card_eq_two.mp hc
  have h₁ : k ∈ rest univ i j := by rw [he]; simp
  have h₂ : l ∈ rest univ i j := by rw [he]; simp
  simp only [rest,mem_erase,mem_univ,and_true] at h₁ h₂
  exact ⟨k,l,h,h₁.2,h₁.1,h₂.2,h₂.1,hkl⟩

def corr (C : Table) (k l : Index) := C k l / √(C k k*C l l)

def supplement (A : Table) (i j k l : Index) := arccos (-corr (conditional A i j) k l)

/-- The ordered average over the two ways to enumerate the complementary
pair avoids an arbitrary choice of enumeration. -/
def theta (A : Table) (i j : Index) := if i = j then 0 else
  (∑ k ∈ rest univ i j, ∑ l ∈ rest univ i j,
    if k=l then 0 else supplement A i j k l)/2

lemma theta_pair (hs : ∀ a b, A a b = A b a) (h : Paired i j k l) :
    theta A i j = supplement A i j k l := by
  have he : supplement A i j l k = supplement A i j k l := by
    have hs' : conditional A i j l k = conditional A i j k l := by
      rw [conditional,conditional,hs l k,correction_symm A i j l k]
    unfold supplement corr
    rw [hs',mul_comm (conditional A i j l l)]
  simp only [theta,ite_eq_right h.ij,h.rest,sum_insert (by simp [h.kl] : k ∉ ({l} : Finset Index)),
    sum_singleton,ite_true,ite_eq_right h.kl,ite_eq_right h.kl.symm,he]
  ring

lemma theta_diag (A : Table) (i : Index) : theta A i i = 0 := by simp [theta]

/-- The complement is bivariate, so Plackett becomes the angle form of
the tetrahedral Schläfli derivative. -/
theorem theta_factor (hP : Plackett Index) (hp : Positive univ A) (hij : i ≠ j) :
    Orthant.factor univ A i j = (2/π) * theta A i j / √(pairDet A i j) := by
  obtain ⟨k,l,h⟩ := complete_pair hij
  have hc := conditional_positive hp (mem_univ _) (mem_univ _) hij
  rw [h.rest] at hc
  have hk := positive_diag_entry hc (i := k) (by simp)
  have hl := positive_diag_entry hc (i := l) (by simp)
  have hd := positive_pair_det hc (by simp) (by simp) h.kl
  rw [Orthant.factor,ite_eq_right hij,h.rest,bivariate hP h.kl hc hk hl (sub_pos.mp hd),
    theta_pair (fun a b => hp.1 a (mem_univ _) b (mem_univ _)) h,supplement,
    arccos_eq_pi_div_two_sub_arcsin,arcsin_neg,corr]
  congr 1
  field_simp
  ring

end PachSelection.Spherical.Tetra
