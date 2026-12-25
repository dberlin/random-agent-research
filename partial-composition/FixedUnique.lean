module
public import FixedRead

@[expose] public section
namespace PartialComposition.Secret.Linear
open scoped Classical

variable {N t : ℕ} {l : List ℕ}

private theorem project_match (v : Valid N) {d c : Choices N (t :: l)}
    {p q : Place N l} {j k : Group N}
    (h : keyAt v (t :: l) d (p,j) = keyAt v (t :: l) c (q,k)) :
    (d.2 p).1 = (c.2 q).1 ∧ j = k ∧
    symbol v t (keyAt v l d.1 p) (d.2 p).2 j = symbol v t (keyAt v l c.1 q) (c.2 q).2 k := by
  have parts : (((d.2 p).1,()),j,symbol v t (keyAt v l d.1 p) (d.2 p).2 j) =
      (((c.2 q).1,()),k,symbol v t (keyAt v l c.1 q) (c.2 q).2 k) :=
    (flatten N t (weight (bits N) l)).injective (Fin.ext h)
  exact ⟨congrArg (fun z => z.1.1) parts, congrArg (fun z => z.2.1) parts,
    congrArg (fun z => z.2.2) parts⟩


/-- No other term, even one using arbitrary slots, has support contained
    in the support of a term with fixed slots. -/
theorem fixed_unique (large : 16 ≤ depth N) (v : Valid N) {l : List ℕ} (fit : Fits N l)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) {c : Choices N l} (hc : Fixed N l c)
    (d : Choices N l) (hit : ∀ p, ∃ q, keyAt v l d p = keyAt v l c q) : d = c := by
  induction l with
  | nil =>
    apply recover_choices large v fit chain
    funext p
    obtain ⟨⟨⟩,h⟩ := hit p
    exact h
  | cons t l ih =>
    have room := label_room large fit.tail.1 chain.tail
    -- All groups of a parent carry the same slot, so their matches must
    -- come from one parent of the fixed term, in the original group order.
    have align (p : Place N l) : ∃ q, keyAt v l d.1 p = keyAt v l c.1 q ∧
        ∀ j, keyAt v (t :: l) d (p,j) = keyAt v (t :: l) c (q,j) := by
      let j₀ : Group N := ⟨0,by unfold groups; positivity⟩
      obtain ⟨⟨q,k⟩,h⟩ := hit (p,j₀)
      have slot := (project_match v h).1.trans (hc.2 q)
      have same (j : Group N) : keyAt v (t :: l) d (p,j) = keyAt v (t :: l) c (q,j) := by
        obtain ⟨⟨r,m⟩,hm⟩ := hit (p,j)
        obtain ⟨hs,rfl,_⟩ := project_match v hm
        have hr := slotAt_injective N l ((hs.trans (hc.2 r)).symm.trans slot)
        subst r
        exact hm
      exact ⟨q, (recover_digit v (lt_of_le_of_lt (key_lt v l d.1 p) room)
        (lt_of_le_of_lt (key_lt v l c.1 q) room) (d := (d.2 p).2) (d' := (c.2 q).2)
        (fun j => (project_match v (same j)).2.2)).1, same⟩
    have old : d.1 = c.1 := ih fit.tail.1 chain.tail hc.1 d.1 fun p => by
      obtain ⟨q,h,_⟩ := align p
      exact ⟨q,h⟩
    apply recover_choices large v fit chain
    funext ⟨p,j⟩
    obtain ⟨q,h,same⟩ := align p
    rw [old] at h
    have hp := fixed_place_eq v hc.1 hc.1 h
    subst q
    exact same j

#check fixed_unique
#print axioms fixed_unique
end PartialComposition.Secret.Linear
