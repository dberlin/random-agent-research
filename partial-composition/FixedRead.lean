module
public import FixedSlots

@[expose] public section
namespace PartialComposition.Secret.Linear
open scoped Classical

noncomputable def supportInput {N : ℕ} (v : Valid N) {l : List ℕ} (c : Choices N l) :
    Cube (Fin N) := fun i => decide (∃ p, keyAt v l c p = i.val)

@[simp] theorem supportInput_true {N : ℕ} (v : Valid N) {l : List ℕ} (c : Choices N l)
    (i : Fin N) : supportInput v c i = true ↔ ∃ p, keyAt v l c p = i.val :=
  decide_eq_true_iff

theorem fixed_place_eq {N : ℕ} (v : Valid N) {l : List ℕ} {c d : Choices N l}
    (hc : Fixed N l c) (hd : Fixed N l d) {p q : Place N l}
    (h : keyAt v l c p = keyAt v l d q) : p = q := by
  cases l with
  | nil => cases p; cases q; rfl
  | cons t l =>
    obtain ⟨p,j⟩ := p
    obtain ⟨q,k⟩ := q
    have parts : (((c.2 p).1,()),j,symbol v t (keyAt v l c.1 p) (c.2 p).2 j) =
        (((d.2 q).1,()),k,symbol v t (keyAt v l d.1 q) (d.2 q).2 k) :=
      (flatten N t (weight (bits N) l)).injective (Fin.ext h)
    rw [Fixed] at hc hd
    rw [hc.2 p, hd.2 q] at parts
    exact Prod.ext (slotAt_injective N l (congrArg (fun z => z.1.1) parts))
      (congrArg (fun z => z.2.1) parts)

/-- With fixed slots, a single position suffices to read a support bit across all choices. -/
theorem fixed_read {N : ℕ} (v : Valid N) (l : List ℕ) (i : Fin N) :
    ∃ p : Place N l, ∀ c d : Choices N l, Fixed N l c → Fixed N l d →
      keyAt v l c p = keyAt v l d p → supportInput v c i = supportInput v d i := by
  have locate : ∃ p : Place N l, ∀ c : Choices N l, Fixed N l c →
      ∀ q, keyAt v l c q = i.val → q = p := by
    by_cases hit : ∃ d : Choices N l, Fixed N l d ∧ ∃ p, keyAt v l d p = i.val
    · obtain ⟨d,hd,p,hp⟩ := hit
      exact ⟨p, fun _ hc _ hq => fixed_place_eq v hc hd (hq.trans hp.symm)⟩
    · exact ⟨position N l ⟨0, by unfold groups; positivity⟩,
        fun c hc q hq => False.elim (hit ⟨c,hc,q,hq⟩)⟩
  obtain ⟨p,hp⟩ := locate
  have read (c : Choices N l) (hc : Fixed N l c) :
      supportInput v c i = true ↔ keyAt v l c p = i.val := by
    rw [supportInput_true]
    refine ⟨?_, fun h => ⟨p,h⟩⟩
    rintro ⟨q,hq⟩
    rwa [← hp c hc q hq]
  refine ⟨p, fun c d hc hd h => ?_⟩
  rw [Bool.eq_iff_iff, read c hc, read d hd, h]

#check supportInput
#print axioms supportInput
#check supportInput_true
#print axioms supportInput_true
#check fixed_read
#print axioms fixed_read
end PartialComposition.Secret.Linear
