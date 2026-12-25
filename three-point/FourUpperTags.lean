module
public import FourUpperBases

@[expose] public section
namespace ThreePoint.Four.Construction
open Finset
open scoped Classical
noncomputable section

variable {I : Type} {T U : Finset Tag} (w : Tag → Wire I) (hw : ∀ t, Avail [] (w t))

attribute [local simp] Finset.insert_subset_iff Finset.singleton_subset_iff

private theorem choose (sep : Separates T) (hi : T ⊆ U) (i j : Row) (a b : Tag)
    (ne : i ≠ j) (only : ∀ t ∈ U, val t i ≠ val t j → t = a ∨ t = b) : a ∈ T ∨ b ∈ T := by
  obtain ⟨t, ht, d⟩ := sep i j ne
  rcases only t (hi ht) d with rfl | rfl
  · exact .inl ht
  · exact .inr ht

-- In the absence of balanced columns at most one singleton can be missing.
include hw in
private theorem noSplit (sep : Separates T) (hi : T ⊆ {A, B, C, D}) :
    Checks (test w T) (budget T) := by
  have ab := choose sep hi 0 1 A B (by decide) (by decide)
  have ac := choose sep hi 0 2 A C (by decide) (by decide)
  have ad := choose sep hi 0 3 A D (by decide) (by decide)
  have bc := choose sep hi 1 2 B C (by decide) (by decide)
  have bd := choose sep hi 1 3 B D (by decide) (by decide)
  have cd := choose sep hi 2 3 C D (by decide) (by decide)
  have casesT : T = {A, B, C} ∨ T = {A, B, D} ∨ T = {A, C, D} ∨ T = {B, C, D} ∨
      T = {A, B, C, D} := by
    by_cases ha : A ∈ T
    · by_cases hb : B ∈ T
      · by_cases hc : C ∈ T
        · by_cases hd : D ∈ T
          · exact .inr (.inr (.inr (.inr (Subset.antisymm hi (by simp [ha, hb, hc, hd])))))
          · exact .inl (Subset.antisymm (by intro t ht; have := hi ht; simp at this ⊢; grind)
              (by simp [ha, hb, hc]))
        · exact .inr (.inl (Subset.antisymm (by intro t ht; have := hi ht; simp at this ⊢; grind)
            (by simp [ha, hb, cd.resolve_left hc])))
      · exact .inr (.inr (.inl (Subset.antisymm (by intro t ht; have := hi ht; simp at this ⊢; grind)
          (by simp [ha, bc.resolve_left hb, bd.resolve_left hb]))))
    · exact .inr (.inr (.inr (.inl (Subset.antisymm
        (by intro t ht; have := hi ht; simp at this ⊢; grind)
        (by simp [ab.resolve_left ha, ac.resolve_left ha, ad.resolve_left ha])))))
  rcases casesT with rfl | rfl | rfl | rfl | rfl
  · exact three w hw A B C (by decide) (by decide)
  · exact three w hw A B D (by decide) (by decide)
  · exact three w hw A C D (by decide) (by decide)
  · exact three w hw B C D (by decide) (by decide)
  · exact four w hw

set_option maxHeartbeats 2000000 in
include hw in
private theorem oneSplit (sep : Separates T) (p : Tag) (hp : p ∈ T)
    (kind : p = P ∨ p = Q ∨ p = R) (hi : T ⊆ {p, A, B, C, D}) :
    Checks (test w T) (budget T) := by
  rcases kind with rfl | rfl | rfl
  · have left := choose sep hi 0 1 A B (by decide) (by decide)
    have right := choose sep hi 2 3 C D (by decide) (by decide)
    rcases left with h | h <;> rcases right with k | k
    · apply splitBase w hw hi P A C (by simp [hp, h, k]) <;> decide +kernel
    · apply splitBase w hw hi P A D (by simp [hp, h, k]) <;> decide +kernel
    · apply splitBase w hw hi P B C (by simp [hp, h, k]) <;> decide +kernel
    · apply splitBase w hw hi P B D (by simp [hp, h, k]) <;> decide +kernel
  · have left := choose sep hi 0 2 A C (by decide) (by decide)
    have right := choose sep hi 1 3 B D (by decide) (by decide)
    rcases left with h | h <;> rcases right with k | k
    · apply splitBase w hw hi Q A B (by simp [hp, h, k]) <;> decide +kernel
    · apply splitBase w hw hi Q A D (by simp [hp, h, k]) <;> decide +kernel
    · apply splitBase w hw hi Q C B (by simp [hp, h, k]) <;> decide +kernel
    · apply splitBase w hw hi Q C D (by simp [hp, h, k]) <;> decide +kernel
  · have left := choose sep hi 1 2 B C (by decide) (by decide)
    have right := choose sep hi 0 3 A D (by decide) (by decide)
    rcases left with h | h <;> rcases right with k | k
    · apply splitBase w hw hi R B A (by simp [hp, h, k]) <;> decide +kernel
    · apply splitBase w hw hi R B D (by simp [hp, h, k]) <;> decide +kernel
    · apply splitBase w hw hi R C A (by simp [hp, h, k]) <;> decide +kernel
    · apply splitBase w hw hi R C D (by simp [hp, h, k]) <;> decide +kernel

set_option maxHeartbeats 1000000 in
include hw in
theorem canonical (sep : Separates T) (hi : T ⊆ allTags) : Checks (test w T) (budget T) := by
  by_cases ne : T = allTags
  · rw [ne]
    exact seven w hw
  by_cases hp : P ∈ T
  · by_cases hq : Q ∈ T
    · apply pair w hw hi ne P Q (by simp [hp, hq]) <;> decide +kernel
    by_cases hr : R ∈ T
    · apply pair w hw hi ne P R (by simp [hp, hr]) <;> decide +kernel
    apply oneSplit w hw sep P hp (by decide)
    intro t ht
    have := hi ht
    simp [allTags] at this ⊢
    grind
  by_cases hq : Q ∈ T
  · by_cases hr : R ∈ T
    · apply pair w hw hi ne Q R (by simp [hq, hr]) <;> decide +kernel
    apply oneSplit w hw sep Q hq (by decide)
    intro t ht
    have := hi ht
    simp [allTags] at this ⊢
    grind
  by_cases hr : R ∈ T
  · apply oneSplit w hw sep R hr (by decide)
    intro t ht
    have := hi ht
    simp [allTags] at this ⊢
    grind
  apply noSplit w hw sep
  intro t ht
  have := hi ht
  simp [allTags] at this ⊢
  grind

#check canonical
#print axioms canonical
end
end ThreePoint.Four.Construction
