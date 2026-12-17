import Useful
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity

noncomputable section
namespace RestrictionEnvelope.Obstruction
open Finset
open scoped Classical

/-- Finite ordered conjunctions and their first-hit index, in the format of `useful_bound`. -/
structure DecisionList (ι : Type) (w : ℕ) where
  Index : Type
  finiteIndex : Fintype Index
  order : LinearOrder Index
  support : Index → Finset ι
  bit : Index → ι → Bool
  name : (ι → Bool) → Index
  width : ∀ t, (support t).card ≤ w
  hit : ∀ x, ∀ i ∈ support (name x), x i = bit (name x) i
  first : ∀ x t, (∀ i ∈ support t, x i = bit t i) → name x ≤ t

variable {ι B C : Type} [Fintype ι] [DecidableEq B] (tag : ι → B)

/-- The empty term wins on the even parity class of a block. -/
def evenBlock (x : ι → Bool) (b : B) : Prop :=
  Even (∑ i : ι with tag i = b, if x i then (1 : ℕ) else 0)

theorem evenBlock_congr (x y : ι → Bool) (b : B) (h : ∀ i, tag i = b → x i = y i) :
    evenBlock tag x b ↔ evenBlock tag y b := by
  unfold evenBlock
  apply iff_of_eq
  apply congrArg (Even : ℕ → Prop)
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_filter.mp hi).2]

/-- The tuple of block first hits: an odd block names its entire word, an even
block names the default. `keep` selects the blocks belonging to a single list. -/
def pattern (keep : B → Prop) (x : ι → Bool) (i : ι) : Option Bool :=
  if keep (tag i) ∧ ¬evenBlock tag x (tag i) then some (x i) else none

private def supp (t : ι → Option Bool) := univ.filter fun i => t i ≠ none

private theorem pattern_matches (keep : B → Prop) (x : ι → Bool) :
    ∀ i ∈ supp (pattern tag keep x), x i = (pattern tag keep x i).getD false := by
  intro i hi
  have h := (mem_filter.mp hi).2
  simp only [pattern] at h ⊢
  split <;> simp_all

/-- Any term satisfied by `x` is a subpattern of its block first hits. -/
private theorem subpattern (keep : B → Prop) (x y : ι → Bool)
    (h : ∀ i ∈ supp (pattern tag keep y), x i = (pattern tag keep y i).getD false) :
    ∀ i ∈ supp (pattern tag keep y), pattern tag keep x i = pattern tag keep y i := by
  have agree (i : ι) (hi : i ∈ supp (pattern tag keep y)) : x i = y i :=
    (h i hi).trans (pattern_matches tag keep y i hi).symm
  intro i hi
  have cond : keep (tag i) ∧ ¬evenBlock tag y (tag i) := by
    by_contra hn
    simp [supp, pattern, hn] at hi
  have e := evenBlock_congr tag x y (tag i) (by
    intro k hk
    apply agree
    simp [supp, pattern, hk, cond])
  simp only [pattern, e, agree i hi]

private def key (keep : B → Prop) (t : Set.range (pattern tag keep)) :=
  toLex (OrderDual.toDual (supp t.val).card, Fintype.equivFin _ t)

@[instance_reducible] private def termOrder (keep : B → Prop) : LinearOrder (Set.range (pattern tag keep)) :=
  LinearOrder.lift' (key tag keep) (by
    intro t u e
    exact (Fintype.equivFin _).injective (congrArg (fun z => (ofLex z).2) e))

/-- Order conjunctions of block terms by decreasing support size, breaking
 ties by a finite enumeration. This gives the same first hit as lexicographic
 ordering, without requiring an order on the set of blocks. -/
def parityList (keep : B → Prop) {w : ℕ}
    (hw : (univ.filter fun i => keep (tag i)).card ≤ w) : DecisionList ι w where
  Index := Set.range (pattern tag keep)
  finiteIndex := inferInstance
  order := termOrder tag keep
  support t := supp t.val
  bit t i := (t.val i).getD false
  name x := ⟨pattern tag keep x, x, rfl⟩
  width := by
    rintro ⟨_, y, rfl⟩
    apply le_trans (card_le_card _) hw
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_contra hn
    simp [supp, pattern, hn] at hi
  hit := pattern_matches tag keep
  first := by
    rintro x ⟨_, y, rfl⟩ h
    let := termOrder tag keep
    have sub := subpattern tag keep x y h
    have hs : supp (pattern tag keep y) ⊆ supp (pattern tag keep x) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, by rw [sub i hi]; exact (mem_filter.mp hi).2⟩
    rcases (card_le_card hs).eq_or_lt with he | hl
    · have same : pattern tag keep x = pattern tag keep y := by
        funext i
        by_cases hi : i ∈ supp (pattern tag keep y)
        · exact sub i hi
        have hx : i ∉ supp (pattern tag keep x) := by rwa [← eq_of_subset_of_card_le hs he.ge]
        simp only [supp, mem_filter, mem_univ, true_and, not_not] at hi hx
        exact hx.trans hi.symm
      exact le_of_eq (Subtype.ext same)
    · change key tag keep ⟨pattern tag keep x, x, rfl⟩ ≤ key tag keep ⟨pattern tag keep y, y, rfl⟩
      exact Prod.Lex.le_iff.mpr (.inl hl)

theorem parityList_eq (keep : B → Prop) {w : ℕ}
    (hw : (univ.filter fun i => keep (tag i)).card ≤ w) (x y : ι → Bool) :
    (parityList tag keep hw).name x = (parityList tag keep hw).name y ↔
      pattern tag keep x = pattern tag keep y := Subtype.ext_iff

theorem parityList_support (keep : B → Prop) {w : ℕ}
    (hw : (univ.filter fun i => keep (tag i)).card ≤ w)
    (t : (parityList tag keep hw).Index) {i : ι}
    (hi : i ∈ (parityList tag keep hw).support t) : keep (tag i) := by
  change Set.range (pattern tag keep) at t
  change i ∈ supp t.val at hi
  obtain ⟨_, y, rfl⟩ := t
  by_contra hn
  simp [supp, pattern, hn] at hi

/-- Multiple disjoint lists and one combined list have the same fibres. -/
theorem split_eq (copy : B → C) {w : ℕ}
    (hw : ∀ c, (univ.filter fun i => copy (tag i) = c).card ≤ w) (x y : ι → Bool) :
    (fun c => (parityList tag (fun b => copy b = c) (hw c)).name x) =
      (fun c => (parityList tag (fun b => copy b = c) (hw c)).name y) ↔
      pattern tag (fun _ => True) x = pattern tag (fun _ => True) y := by
  rw [funext_iff]
  simp only [parityList_eq]
  constructor
  · intro h
    funext i
    simpa [pattern] using congrFun (h (copy (tag i))) i
  · intro h c
    funext i
    by_cases hi : copy (tag i) = c
    · simpa [pattern, hi] using congrFun h i
    · simp [pattern, hi]

#print axioms parityList
#print axioms split_eq
end RestrictionEnvelope.Obstruction
