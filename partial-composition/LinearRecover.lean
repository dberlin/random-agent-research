module
public import LinearExplicit

@[expose] public section
namespace PartialComposition.Secret.Linear
open scoped Classical

variable {N t : ℕ} {l : List ℕ}

private theorem key_lt (v : Valid N) (l : List ℕ) (c : Choices N l) (p : Place N l) :
    keyAt v l c p < inputs N l := by
  cases l with
  | nil => exact Bool.toNat_lt _
  | cons t l => exact (flatten N t (weight (bits N) l)
      (((c.2 p.1).1,()),p.2,symbol v t (keyAt v l c.1 p.1) (c.2 p.1).2 p.2)).isLt

/-- The half bits reveal the parent label and the chosen pattern. The
    remaining bits of the letters reveal the within-half digits. -/
private theorem recover_digit (v : Valid N) {i i' : ℕ} {d d' : Digit N t}
    (hi : i + 1 < 2^labels N) (hi' : i' + 1 < 2^labels N)
    (eq : ∀ j, symbol v t i d j = symbol v t i' d' j) : i = i' ∧ d = d' := by
  let s (n : ℕ) := Fin.ofNat (2^labels N) (n+1)
  let pat (n : ℕ) := selectPattern (reader N) (s n) (v.count _) v.le
  have both (j : Group N) : ((pat i d.1).val j, d.2 j) = ((pat i' d'.1).val j, d'.2 j) :=
    (halves t).symm.injective (eq j)
  have bits : (pat i d.1).val = (pat i' d'.1).val := funext fun j => congrArg Prod.fst (both j)
  have labelsEq : s i = s i' := (pat i d.1).property.symm.trans
    ((congrArg (reader N) bits).trans (pat i' d'.1).property)
  have val : i = i' := by
    have h := congrArg Fin.val labelsEq
    change (i+1) % 2^labels N = (i'+1) % 2^labels N at h
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h
    exact Nat.succ.inj h
  subst i'
  exact ⟨rfl, Prod.ext ((pat i).injective (Subtype.ext bits))
    (funext fun j => congrArg Prod.snd (both j))⟩

/-- Ordered address vectors, even with the colors erased, have no collisions.
    This says nothing about equality after ignoring order or repeated literals. -/
theorem recover_choices (large : 16 ≤ depth N) (v : Valid N) (fit : Fits N l)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) : Function.Injective (keyAt v l) := by
  induction l with
  | nil =>
    intro c d e
    have h := congrFun e ()
    change Bool at c d
    cases c <;> cases d <;> first | rfl | contradiction
  | cons t l ih =>
    rintro ⟨c,a⟩ ⟨d,b⟩ eq
    have room := label_room large fit.tail.1 chain.tail
    have read (p : Place N l) : keyAt v l c p = keyAt v l d p ∧ a p = b p := by
      have parts (j : Group N) : (((a p).1,()),j,symbol v t (keyAt v l c p) (a p).2 j) =
          (((b p).1,()),j,symbol v t (keyAt v l d p) (b p).2 j) :=
        (flatten N t (weight (bits N) l)).injective (Fin.ext (congrFun eq (p,j)))
      obtain ⟨old,digit⟩ := recover_digit v
        (lt_of_le_of_lt (key_lt v l c p) room) (lt_of_le_of_lt (key_lt v l d p) room)
        (d:=(a p).2) (d':=(b p).2) (fun j => congrArg (fun z => z.2.2) (parts j))
      let j : Group N := ⟨0,by unfold groups; positivity⟩
      exact ⟨old, Prod.ext (congrArg (fun z => z.1.1) (parts j)) digit⟩
    exact Prod.ext (ih fit.tail.1 chain.tail (funext fun p => (read p).1))
      (funext fun p => (read p).2)

theorem recover_index (large : 16 ≤ depth N) :
    Function.Injective (fun i => (emitTerm N large i).2.1) := by
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  intro i j h
  apply (unpack N (plan N)).injective
  apply recover_choices large (valid large) (l:=plan N) total.le chain
  funext p
  obtain ⟨a,rfl⟩ := (position N (plan N)).surjective p
  have val (k) := (materialize_spec (valid large) (plan N) (unpack N (plan N) k)).2 a
  exact (val i).symm.trans ((congrArg (fun x : Vector ℕ (groups N ^ (plan N).length) =>
    x[a.val]) h).trans (val j))

#check recover_choices
#print axioms recover_choices
#check recover_index
#print axioms recover_index
end PartialComposition.Secret.Linear
