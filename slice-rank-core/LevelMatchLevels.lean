module

public import LevelMatchFamily

@[expose] public section
noncomputable section
namespace SliceCore.LevelMatch
open Finset Classical

variable {r L : ℕ}
abbrev Group (r : ℕ) := Fin r × ℕ

def groups (r L : ℕ) : Finset (Group r) := univ ×ˢ range L

def Covers (L : ℕ) (E : Finset (Group r)) : Prop :=
  ∀ a : Fin r → ℕ, (∑ i, a i) + 1 = L → ∃ i, (i,a i) ∈ E

def row (E : Finset (Group r)) (i : Fin r) := E.filter fun g => g.1 = i

lemma sum_rows (E : Finset (Group r)) : ∑ i, #(row E i) = #E :=
  (card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => mem_univ _)).symm

lemma first_gap (E : Finset (Group r)) (i : Fin r) :
    ∃ m ≤ #(row E i), (i,m) ∉ E := by
  let s := row E i
  obtain ⟨m,hm,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show #(s.image Prod.snd) < #(range (#s+1)) by rw [card_range]; exact Nat.lt_succ_of_le card_image_le)
  exact ⟨m,Nat.le_of_lt_succ (mem_range.mp hm),fun h => hn (mem_image_of_mem Prod.snd
    (show (i,m) ∈ s from mem_filter.mpr ⟨h,rfl⟩))⟩

private lemma pair_gap (E : Finset (Group r)) (i j : Fin r)
    (a : ℕ) (ha : #(row E i)+#(row E j) < a) :
    ∃ x y, x+y+1=a ∧ (i,x) ∉ E ∧ (j,y) ∉ E := by
  let bad := (row E i).image Prod.snd ∪ (row E j).image (fun g => a-1-g.2)
  have hb : #bad < #(range a) := by
    rw [card_range]
    exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) ha
  obtain ⟨x,hx,h⟩ := exists_mem_notMem_of_card_lt_card hb
  have := mem_range.mp hx
  refine ⟨x,a-1-x,by omega,fun he => h (mem_union_left _ ?_),fun he => h (mem_union_right _ ?_)⟩
  · exact mem_image.mpr ⟨(i,x),mem_filter.mpr ⟨he,rfl⟩,rfl⟩
  · exact mem_image.mpr ⟨(j,a-1-x),mem_filter.mpr ⟨he,rfl⟩,by dsimp; omega⟩

/-- Offsets on all but two axes can be chosen greedily; complementary
pairs on the last two then require one distinct payment apiece. -/
theorem transversal (hr : 2 ≤ r) {E : Finset (Group r)} (h : Covers L E) : L ≤ #E := by
  by_contra! hlt
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  have hne : i ≠ j := by simp [i,j]
  let T := (univ.erase i).erase j
  have split (f : Fin r → ℕ) : (∑ k, f k) = f i + (f j + ∑ k ∈ T, f k) := by
    unfold T
    rw [add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),add_sum_erase _ _ (mem_univ _)]
  choose f hf hf' using first_gap E
  have bound := sum_le_sum (s := T) (fun k _ => hf k)
  have count := sum_rows E
  rw [split] at count
  obtain ⟨x,y,he,hx,hy⟩ := pair_gap E i j (L - ∑ k ∈ T, f k) (by omega)
  let g (k : Fin r) := if k = i then x else if k = j then y else f k
  have gi : g i = x := by simp [g]
  have gj : g j = y := by simp [g,hne.symm]
  have e : (∑ k ∈ T, g k) = ∑ k ∈ T, f k := by
    apply sum_congr rfl
    intro k hk
    simp only [T,mem_erase] at hk
    simp [g,hk.1,hk.2.1]
  obtain ⟨k,hk⟩ := h g (by rw [split,gi,gj,e]; omega)
  by_cases ki : k = i
  · subst k; rw [gi] at hk; exact hx hk
  by_cases kj : k = j
  · subst k; rw [gj] at hk; exact hy hk
  exact hf' k (by simpa [g,ki,kj] using hk)

theorem private_tuple (hr : 2 ≤ r) {E : Finset (Group r)} (h : Covers L E) (e : #E = L)
    {g : Group r} (hg : g ∈ E) :
    ∃ a : Fin r → ℕ, (∑ i, a i) + 1 = L ∧ (g.1,a g.1) = g ∧
      ∀ j, j ≠ g.1 → (j,a j) ∉ E := by
  have ne : ¬ Covers L (E.erase g) := fun hc => by
    have := transversal hr hc
    have := card_erase_add_one hg
    omega
  unfold Covers at ne
  push Not at ne
  obtain ⟨a,ha,hn⟩ := ne
  have eq (j : Fin r) (hj : (j,a j) ∈ E) : (j,a j) = g :=
    by_contra fun hne => hn j (mem_erase.mpr ⟨hne,hj⟩)
  obtain ⟨j,hj⟩ := h a ha
  have hj' : j = g.1 := congrArg Prod.fst (eq j hj)
  refine ⟨a,ha,hj' ▸ eq j hj,fun k hk he => hk (congrArg Prod.fst (eq k he))⟩

#check transversal
#print axioms transversal
#check private_tuple
#print axioms private_tuple
end SliceCore.LevelMatch
