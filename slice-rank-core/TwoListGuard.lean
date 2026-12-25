module

public import TwoListGuardMark
public import TwoListGuardPad

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Layout
open Classical Finset

variable {I F J D : Type} {X : I → Type} [Field F] {a b c o : I}
  [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [Nonempty J] [Fintype D]
  (M : Layout X J D a b c o)

abbrev Slot := PairSlot X a b ⊕ Σ d, (M.sector d).Slot

def second : M.Slot → Cut I := Sum.elim (pair X M.ab) (fun z => (M.sector z.1).list z.2)

omit [Fintype I] [∀ i, Nonempty (X i)] [Nonempty J] in
theorem length : Fintype.card M.Slot =
    (Fintype.card (X a) - 1 + (Fintype.card (X b) - 1)) +
      ∑ d, ((M.sector d).n + (Fintype.card (X a) + 1)) := by
  simp [Slot,Sector.Slot,PairSlot,Except,Fintype.card_sigma]

omit [∀ i, Nonempty (X i)] in
theorem second_force (sep : ∀ d, (M.sector d).Separates F M.star)
    (S : ∀ i, Finset (X i)) (ext : ∀ j, Extends S (M.data F j) (patterns M.second))
    (base : ∀ i, (S i).Nonempty) (ha : ∀ s, s ∈ S a) (hb : ∀ t, t ∈ S b) :
    ∀ i v, v ∈ S i := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have hc (w) : w ∈ S c := by
    apply force_key M.ab M.ac M.bc Sum.inl Sum.inl_injective (fun _ => rfl)
      (ext j) base ha hb (M.key w).1 (M.key w).2 w
    intro x s t
    exact M.at_key j w x (Prod.ext s t)
  suffices step : ∀ n i, M.level i < n → ∀ v, v ∈ S i from
    fun i => step _ i (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro i hi
    rcases M.cover i with rfl | rfl | rfl | ⟨d,rfl⟩
    · exact ha
    · exact hb
    · exact hc
    · let e (k : (M.sector d).Slot) : M.Slot := .inr ⟨d,k⟩
      have inj : Function.Injective e := by intro k k' h; simpa [e] using h
      exact (M.sector d).force M.ac M.star (sep d) (M.shows d) e inj (fun _ => rfl)
        ext base (fun r hr => ih r ((M.before d r hr).trans_le (Nat.le_of_lt_succ hi)))

/-- The two actual ordered lists, uniform in the field. Every box that
extends their supplied factors contains every input and every output label. -/
theorem two_lists (sep : ∀ d, (M.sector d).Separates F M.star)
    (S : ∀ i, Finset (X i))
    (first : ∀ j, Extends S (M.data F j) (patterns (pair X M.ab)))
    (second : ∀ j, Extends S (M.data F j) (patterns M.second)) :
    ∀ i, S i = univ := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨base,ha,hb⟩ := M.first_force j (first j)
  exact fun i => eq_univ_of_forall (M.second_force sep S second base ha hb i)

/-- Adding one guard removes the first-list hypothesis. -/
theorem one_list (sep : ∀ d, (M.sector d).Separates F M.star)
    (wide : ∀ i, i ≠ a → i ≠ b → Fintype.card M.Slot + 1 ≤ Fintype.card (X i))
    (S : ∀ i, Finset (Pad X (Fintype.card M.Slot) i))
    (ext : ∀ j, Extends S (attach (M.data F) (Fintype.card M.Slot) j) (patterns M.second)) :
    ∀ i, S i = univ := by
  let : Nonempty I := ⟨a⟩
  have cost := M.length
  have lower : Fintype.card (X a) - 1 + (Fintype.card (X b) - 1) ≤ Fintype.card M.Slot :=
    cost.symm ▸ Nat.le_add_right _ _
  have force := attach_force a b (fun k => by
    change 1 < (M.second ((Fintype.equivFin _).symm k)).pat.parts.card
    rw [Cut.two]; decide) (by omega) (by omega) wide (M.second_force sep) S ext
  exact fun i => eq_univ_of_forall (force i)

/-- Output lower bounds including the exact loss of one data group. -/
theorem output [Fintype J] {N : ℕ} (groups : X o ≃ J × Fin N)
    (sep : ∀ d, (M.sector d).Separates F M.star) (S : ∀ i, Finset (X i))
    (first : ∀ j, Extends S (M.data F j) (patterns (pair X M.ab)))
    (second : ∀ j, Extends S (M.data F j) (patterns M.second)) :
    (S o).card = Fintype.card J * N := by
  rw [M.two_lists sep S first second o,card_univ,Fintype.card_congr groups,
    Fintype.card_prod,Fintype.card_fin]

theorem guarded_output [Fintype J] {N : ℕ} (groups : X o ≃ J × Fin N)
    (sep : ∀ d, (M.sector d).Separates F M.star)
    (wide : ∀ i, i ≠ a → i ≠ b → Fintype.card M.Slot + 1 ≤ Fintype.card (X i))
    (S : ∀ i, Finset (Pad X (Fintype.card M.Slot) i))
    (ext : ∀ j, Extends S (attach (M.data F) (Fintype.card M.Slot) j) (patterns M.second)) :
    (S o).card = (Fintype.card (Option J) - 1) * N ∧
      Fintype.card (Option J) * N ≤ 2 * (S o).card := by
  have card : Fintype.card (Pad X (Fintype.card M.Slot) o) =
      max (Fintype.card M.Slot + 1) (Fintype.card (X o)) := Fintype.card_fin _
  rw [M.one_list sep wide S ext o,card_univ,card,
    max_eq_right (wide o M.ao.symm M.bo.symm),Fintype.card_congr groups,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Nat.add_sub_cancel]
  refine ⟨rfl,?_⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by have := Fintype.card_pos (α := J); omega)

#check length
#print axioms length
#check second_force
#print axioms second_force
#check two_lists
#print axioms two_lists
#check one_list
#print axioms one_list
#check output
#print axioms output
#check guarded_output
#print axioms guarded_output
end SliceCore.Block.Joint.TwoList.Layout
