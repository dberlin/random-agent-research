module
public import LinearMarginals
public import ProjectionFibers
public import FixedSlots

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset
open scoped Classical
noncomputable section

variable {N t : ℕ}

private theorem restricted_count (s : Label N) (J : Finset (Group N)) (z : J → Bool) :
    Nat.card {b : {b // reader N b = s} // (fun j : J => b.val j.val) = z} =
      Nat.card {b : Group N → Bool // reader N b = s ∧
        ∀ j, ∀ h : j ∈ J, b j = z ⟨j,h⟩} := by
  apply Nat.card_congr
  refine ⟨fun b => ⟨b.val.val, b.val.property, fun j h => congrFun b.property ⟨j,h⟩⟩,
    fun b => ⟨⟨b.val, b.property.1⟩, funext fun j => b.property.2 j j.property⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- A different parent label can be hidden by permuting the pattern numbers.
    The independent within-half digits need not change. -/
theorem digit_swap (large : 16 ≤ depth N) (v : Valid N) (i i' : ℕ)
    (J : Finset (Group N)) (small : J.card < groups N / 4) :
    ∃ e : Equiv.Perm (Digit N t), ∀ d j, j ∈ J → symbol v t i' (e d) j = symbol v t i d j := by
  let s := Fin.ofNat (2^labels N) (i+1)
  let u := Fin.ofNat (2^labels N) (i'+1)
  let obs (a : Label N) (b : {b // reader N b = a}) (j : J) := b.val j.val
  have counts (z : J → Bool) : Nat.card {b // obs s b = z} = Nat.card {b // obs u b = z} := by
    unfold obs
    rw [restricted_count, restricted_count]
    let y (j : Group N) := if h : j ∈ J then z ⟨j,h⟩ else false
    have eq (b : Group N → Bool) : (∀ j, ∀ h : j ∈ J, b j = z ⟨j,h⟩) ↔ ∀ j ∈ J, b j = y j := by
      constructor <;> intro h j hj <;> simpa only [y, dite_eq_left hj] using h j hj
    simpa only [← eq] using reader_marginals large J small s u y
  obtain ⟨e,he⟩ := match_fibers (obs s) (obs u) counts
  let pick (a : Label N) := selectPattern (reader N) a (v.count a) v.le
  let f := (pick s).trans (e.trans (pick u).symm)
  refine ⟨Equiv.prodCongr f (Equiv.refl _), ?_⟩
  intro d j hj
  change (halves t).symm (((pick u) (f d.1)).val j, d.2 j) =
    (halves t).symm (((pick s) d.1).val j, d.2 j)
  have val : pick u (f d.1) = e (pick s d.1) := (pick u).apply_symm_apply _
  rw [val, show (e (pick s d.1)).val j = (pick s d.1).val j from congrFun (he _) ⟨j,hj⟩]

/-- Collapse a set of inspected positions bottom-up. Only a parent with at
    least k/4 inspected children needs to stay marked at the next level. -/
inductive Thin (N : ℕ) : (l : List ℕ) → Finset (Place N l) → Prop
  | seed : Thin N [] ∅
  | step {t : ℕ} {l : List ℕ} {S : Finset (Place N l × Group N)} {H : Finset (Place N l)}
      (old : Thin N l H)
      (light : ∀ p, p ∉ H → ∃ J : Finset (Group N), J.card < groups N / 4 ∧
        ∀ j, (p,j) ∈ S → j ∈ J) : Thin N (t :: l) S

theorem thin_of_card {l : List ℕ} (S : Finset (Place N l))
    (small : S.card < (groups N / 4)^l.length) : Thin N l S := by
  induction l with
  | nil =>
    have empty : S = ∅ := card_eq_zero.mp (by simpa using small)
    rw [empty]; exact .seed
  | cons t l ih =>
    rw [List.length_cons, pow_succ] at small
    obtain ⟨H, size, light⟩ := heavy_parents (X:=Place N l) (Y:=Group N) S small
    exact .step (ih H size) light

/-- The permutation acts on list indices, not input variables. It may depend
    on the observed positions but is simultaneous for all address values. -/
theorem projection_swap (large : 16 ≤ depth N) (v : Valid N) {l : List ℕ}
    {S : Finset (Place N l)} (thin : Thin N l S) :
    ∃ e : Equiv.Perm (Choices N l), ∀ c, colorAt N l (e c) = Bool.not (colorAt N l c) ∧
      (∀ p ∈ S, keyAt v l (e c) p = keyAt v l c p) ∧
      (Fixed N l (e c) ↔ Fixed N l c) := by
  induction thin with
  | seed =>
    refine ⟨(⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ : Equiv.Perm Bool), ?_⟩
    exact fun _ => ⟨rfl, fun _ hp => (notMem_empty _ hp).elim, Iff.rfl⟩
  | @step t l S H old light ih =>
    obtain ⟨e,he⟩ := ih
    have localMatch (c : Choices N l) (p : Place N l) :
        ∃ f : Equiv.Perm (Digit N t), ∀ d j, (p,j) ∈ S →
          symbol v t (keyAt v l (e c) p) (f d) j = symbol v t (keyAt v l c p) d j := by
      by_cases h : p ∈ H
      · refine ⟨Equiv.refl _, fun d j _ => ?_⟩
        rw [(he c).2.1 p h]; rfl
      obtain ⟨J,hJ,cover⟩ := light p h
      obtain ⟨f,hf⟩ := digit_swap (t:=t) large v (keyAt v l c p) (keyAt v l (e c) p) J hJ
      exact ⟨f,fun d j hj => hf d j (cover j hj)⟩
    choose f hf using localMatch
    let step (c : Choices N l) := Equiv.piCongrRight fun p : Place N l =>
      Equiv.prodCongr (Equiv.refl (Fin (weight (bits N) l))) (f c p)
    refine ⟨Equiv.prodShear e step, ?_⟩
    rintro ⟨c,a⟩
    refine ⟨(he c).1, ?_, and_congr (he c).2.2 Iff.rfl⟩
    rintro ⟨p,j⟩ hj
    change (flatten N t _ (((a p).1,()),j,symbol v t (keyAt v l (e c) p) (f c p (a p).2) j)).val = _
    rw [hf c p _ j hj]; rfl

#check digit_swap
#print axioms digit_swap
#check thin_of_card
#print axioms thin_of_card
#check projection_swap
#print axioms projection_swap
end
end PartialComposition.Secret.Linear
