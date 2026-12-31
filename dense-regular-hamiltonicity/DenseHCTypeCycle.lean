module

public import DenseHCCuts

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

variable {I V : Type} {H : DGraph I}

/-- Every member has some successor in the set. -/
def Live (H : DGraph I) (A : Finset I) := A.Nonempty ∧ ∀ i ∈ A, ∃ j ∈ A, H i j

/-- The types are the graph of a permutation of a nonempty subset of labels. -/
structure TypeCycle (H : DGraph I) where
  labels : Finset I
  nonempty : labels.Nonempty
  next : Equiv.Perm labels
  edge : ∀ x : labels, H x (next x)

theorem Live.cycle {A : Finset I} (h : Live H A) : Nonempty (TypeCycle H) := by
  let choices := A.powerset.filter (Live H)
  have ne : choices.Nonempty := ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  obtain ⟨B,hb,hmin⟩ := exists_min_image choices Finset.card ne
  obtain ⟨hBA,hne,hnext⟩ := mem_filter.mp hb
  have step : ∀ x : B, ∃ y : B, H x y := by
    intro x
    obtain ⟨y,hy,he⟩ := hnext x x.2
    exact ⟨⟨y,hy⟩,he⟩
  choose f hf using step
  let R := univ.image fun x : B => (f x).val
  have sub : R ⊆ B := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact (f x).2
  have image : ∀ x : B, (f x).val ∈ R := fun x => mem_image_of_mem _ (mem_univ x)
  have ok : R ∈ choices := by
    obtain ⟨b,hb'⟩ := hne
    refine mem_filter.mpr ⟨mem_powerset.mpr (sub.trans (mem_powerset.mp hBA)),
      ⟨_,image ⟨b,hb'⟩⟩, ?_⟩
    intro y hy
    exact ⟨_,image ⟨y,sub hy⟩,hf ⟨y,sub hy⟩⟩
  have eq : R = B := eq_of_subset_of_card_le sub (hmin R ok)
  have surj : Function.Surjective f := by
    intro y
    have hy : y.val ∈ R := eq.symm ▸ y.2
    obtain ⟨x,_,he⟩ := mem_image.mp hy
    exact ⟨x,Subtype.ext he⟩
  exact ⟨⟨B,hne,Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj,surj⟩,hf⟩⟩

namespace TypeCycle

variable (d : TypeCycle H)

noncomputable def types : Finset (I × I) := univ.image fun i : d.labels => (i.val,(d.next i).val)

theorem types_nonempty : d.types.Nonempty := by
  obtain ⟨i,hi⟩ := d.nonempty
  exact ⟨_,mem_image_of_mem _ (mem_univ (⟨i,hi⟩ : d.labels))⟩

theorem types_card [Fintype I] : d.types.card ≤ Fintype.card I := by
  calc
    _ ≤ (univ : Finset d.labels).card := card_image_le
    _ = d.labels.card := by simp
    _ ≤ _ := card_le_univ _

theorem types_edge {t : I × I} (ht : t ∈ d.types) : H t.1 t.2 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp ht
  exact d.edge x

end TypeCycle

private theorem pair_card [Fintype V] {rank : V → ℕ} {color : V → I × I}
    {T : Finset (I × I)} {S : Finset V} (pairs : Paired rank color T S)
    {t : I × I} (ht : t ∈ T) (P : V → Prop)
    (eq : ∀ x ∈ S, P x ↔ color x = t) : Nat.card {i // i ∈ S ∧ P i} = 2 := by
  obtain ⟨a,b,ha,hb,ea,eb,lt,only,_⟩ := pairs.pair _ ht
  have ne : a ≠ b := fun e => (ne_of_lt lt) (congrArg rank e)
  have he : (univ.filter fun i => i ∈ S ∧ P i) = {a,b} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hi,hp⟩; exact only _ hi ((eq i hi).mp hp)
    · rintro (rfl|rfl)
      · exact ⟨ha,(eq _ ha).mpr ea⟩
      · exact ⟨hb,(eq _ hb).mpr eb⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, he]
  simp [ne]

theorem TypeCycle.balance [Fintype V] (d : TypeCycle H) {p : Labels V I} {f : V → V}
    (hc : OneCycle f) {rank : V → ℕ} {S : Finset V}
    (pairs : Paired rank (arcType p f) d.types S) : Balanced p (cut f S) := by
  apply cut.balance hc
  intro i
  by_cases hi : i ∈ d.labels
  · let a : d.labels := ⟨i,hi⟩
    let b := d.next.symm a
    have hr : Nat.card {x // x ∈ S ∧ p.row x = i} = 2 := by
      apply pair_card pairs (show (a.val,(d.next a).val) ∈ d.types from
        mem_image_of_mem _ (mem_univ a)) (fun x => p.row x = i)
      intro x hx
      obtain ⟨y,_,ey⟩ := mem_image.mp (pairs.only _ hx)
      change (arcType p f x).1 = a.val ↔ _
      rw [← ey]
      exact ⟨fun he => congrArg (fun j : d.labels => (j.val,(d.next j).val)) (Subtype.ext he),
        fun he => congrArg Prod.fst he⟩
    have hc' : Nat.card {x // x ∈ S ∧ p.col (f x) = i} = 2 := by
      apply pair_card pairs (show (b.val,(d.next b).val) ∈ d.types from
        mem_image_of_mem _ (mem_univ b)) (fun x => p.col (f x) = i)
      intro x hx
      obtain ⟨y,_,ey⟩ := mem_image.mp (pairs.only _ hx)
      change (arcType p f x).2 = a.val ↔ _
      rw [← ey]
      have eb : d.next b = a := d.next.apply_symm_apply a
      constructor
      · intro he
        have e : y = b := d.next.injective ((Subtype.ext he).trans eb.symm)
        rw [e]
      · intro he
        exact (congrArg Prod.snd he).trans (congrArg Subtype.val eb)
    exact hr.trans hc'.symm
  · have no : ∀ x ∈ S, p.row x ≠ i ∧ p.col (f x) ≠ i := by
      intro x hx
      obtain ⟨y,_,ey⟩ := mem_image.mp (pairs.only _ hx)
      change (arcType p f x).1 ≠ i ∧ (arcType p f x).2 ≠ i
      rw [← ey]
      exact ⟨fun e => hi (e ▸ y.2), fun e => hi (e ▸ (d.next y).2)⟩
    have e : (fun x => x ∈ S ∧ p.row x = i) = (fun x => x ∈ S ∧ p.col (f x) = i) := by
      funext x
      exact propext ⟨fun h => ((no _ h.1).1 h.2).elim, fun h => ((no _ h.1).2 h.2).elim⟩
    exact congrArg (fun P : V → Prop => Nat.card (Subtype P)) e

end DenseHC.Factor
