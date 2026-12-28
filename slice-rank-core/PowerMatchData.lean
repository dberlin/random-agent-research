module

public import PowerPrescribedRank
public import PowerSharedSpikes

/-! A family indexed by the eligible passive tuples. The marking on each
active axis is injective; no completion can alter a row of a marked member. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Prescribed
open Classical Finset

variable {I L F P : Type} {X : I → Type} [Field F] (A : Finset I)
  (T : (∀ i, X i) → F) (G : SimpleGraph I) (a : ∀ i, X i → L)

structure Marking (P : Type) where
  row : P → ∀ i : PassiveAxis A, X i.val
  mark : P → ∀ i : A, X i.val
  fresh : ∀ i, Function.Injective (fun p => mark p i)
  valid : ∀ p x, Valid G.Adj a (join A (row p) x)
  spike : ∀ p x, curry A T (row p) x = if x = mark p then 1 else 0
  support : ∀ r x, curry A T r x ≠ 0 → ∃ p, r = row p

namespace Marking
variable {A : Finset I} {T : (∀ i, X i) → F} {G : SimpleGraph I} {a : ∀ i, X i → L} [Fintype I] [∀ i, Fintype (X i)] [Fintype P]

omit [Fintype I] in
theorem completion (D : Marking A T G a P) (ha : A.Nonempty) :
    completionRank A T G a ha = Fintype.card P := by
  apply le_antisymm
  · refine ((least A T G a ha).2 ⟨T,fun _ _ => rfl,rfl⟩).trans (rank_le A _ ha
      ((admits_iff_shared A T _).mpr ?_))
    let i : A := ⟨ha.choose,ha.choose_spec⟩
    refine Shared.spikes_cover (curry A T) i (fun p v => v = D.mark p i)
      (fun _ _ _ e h => e.trans h.symm) ?_
    intro r
    by_cases nz : ∃ x, curry A T r x ≠ 0
    · obtain ⟨x,hx⟩ := nz
      obtain ⟨p,rfl⟩ := D.support r x hx
      refine Or.inr ⟨p,fun y h => ?_⟩
      have eq : y = D.mark p := by
        by_contra ne
        exact h (by rw [D.spike,ite_eq_right ne])
      rw [eq]
    · exact Or.inl (fun x => Classical.byContradiction fun hx => nz ⟨x,hx⟩)
  · obtain ⟨W,hW,eq⟩ := (least A T G a ha).1
    rw [← eq]
    apply Shared.spikes_le ((admits_iff_shared A W _).mp (ranked A W ha)) D.row D.mark D.fresh
    intro p y
    exact (hW _ (D.valid p y)).trans (D.spike p y)

omit [Field F] [Fintype I] [Fintype P] [∀ i, Fintype (X i)] in
private theorem restricted_entry (S : ∀ i, Finset (X i)) (r : ∀ j : PassiveAxis A, S j.val)
    (y : ∀ i : A, S i.val) :
    curry A (restrict T S) r y = curry A T (fun j => (r j).val) (fun i => (y i).val) := by
  unfold curry restrict
  apply congrArg T
  funext i
  unfold join
  split <;> rfl

omit [Fintype I] [Fintype P] [∀ i, Fintype (X i)] in
private theorem unique_entry (D : Marking A T G a P) (S : ∀ i, Finset (X i))
    (r : ∀ j : PassiveAxis A, S j.val) (y z : ∀ i : A, S i.val)
    (hy : curry A (restrict T S) r y ≠ 0) (hz : curry A (restrict T S) r z ≠ 0) : y = z := by
  rw [restricted_entry] at hy hz
  obtain ⟨p,e⟩ := D.support _ _ hy
  rw [e,D.spike] at hy hz
  have eq (v : ∀ i : A, S i.val)
      (h : (if (fun i => (v i).val) = D.mark p then (1 : F) else 0) ≠ 0) :
      (fun i => (v i).val) = D.mark p := by
    by_contra ne
    exact h (ite_eq_right ne)
  funext i
  exact Subtype.ext (congrFun ((eq y hy).trans (eq z hz).symm) i)
omit [Fintype P] [∀ i, Fintype (X i)] in
theorem box_le (D : Marking A T G a P) (ha : A.Nonempty) (S : ∀ i, Finset (X i)) :
    rank A (restrict T S) ha ≤ ∏ j : PassiveAxis A, (S j.val).card := by
  let R := ∀ j : PassiveAxis A, S j.val
  have count : Fintype.card R = ∏ j : PassiveAxis A, (S j.val).card := by
    simp only [R,Fintype.card_pi,Fintype.card_coe]
  rw [← count]
  refine rank_le A _ ha ((admits_iff_shared A _ _).mpr ?_)
  let i : A := ⟨ha.choose,ha.choose_spec⟩
  refine Shared.spikes_cover _ i (fun r : R => fun v =>
    ∃ x, curry A (restrict T S) r x ≠ 0 ∧ x i = v) ?_ ?_
  · rintro r _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact congrFun (D.unique_entry S r x y hx hy) i
  · exact fun r => Or.inr ⟨r,fun x hx => ⟨x,hx,rfl⟩⟩

#print axioms completion
#print axioms box_le
end Marking
end SliceCore.TensorTransport.Power.Prescribed
