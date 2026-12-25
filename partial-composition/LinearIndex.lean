module
public import LinearDirectory
public import LinearRetained

@[expose] public section
namespace PartialComposition.Secret.Linear

/-- Occurrences, not a set of distinct variables. -/
def Place (N : ℕ) : List ℕ → Type
  | [] => Unit
  | _ :: l => Place N l × Group N

/-- The seed bit, followed at each step by one row, pattern and set of
    within-half digits per old occurrence. No rejected candidates. -/
def Choices (N : ℕ) : List ℕ → Type
  | [] => Bool
  | t :: l => Choices N l × (Place N l → Fin (weight (bits N) l) × Digit N t)

variable {N n : ℕ} {l : List ℕ} {P : Printed n}

/-- Precisely the side conditions needed for numerical pattern selection. -/
structure Valid (N : ℕ) : Prop where
  le : labels N ≤ groups N
  count : ∀ s, Fintype.card {b // reader N b = s} * 2^labels N = 2^groups N

def symbol (v : Valid N) (t : ℕ) (i : ℕ) (d : Digit N t) (j : Group N) : Letter t :=
  let s := Fin.ofNat (2^labels N) (i+1)
  let b := selectPattern (reader N) s (v.count s) v.le d.1
  (halves t).symm (b.val j, d.2 j)

/-- The numeric generator needs the schedule and its mixed-radix digits, not
    the existential printed family, real measures, or a list of witnesses. -/
def keyAt (v : Valid N) : (l : List ℕ) → Choices N l → Place N l → ℕ
  | [], c, _ => Bool.toNat c
  | t :: l, c, p =>
    let i := keyAt v l c.1 p.1
    let a := c.2 p.1
    (flatten N t (weight (bits N) l) ((a.1,()),p.2,symbol v t i a.2 p.2)).val

def colorAt (N : ℕ) : (l : List ℕ) → Choices N l → Bool
  | [], c => c
  | _ :: l, c => colorAt N l c.1

structure Access (N : ℕ) (l : List ℕ) {n : ℕ} (P : Printed n) where
  place : Place N l ≃ P.L
  unrank : Choices N l ≃ Kept P.family
  key : ∀ v : Valid N, ∀ c i,
    (P.family.key (unrank c).val (place i)).val = keyAt v l c i
  color : ∀ c, P.family.color (unrank c).val = colorAt N l c

namespace Access

def seed : Access N [] Printed.seed where
  place := Equiv.refl Unit
  unrank := ⟨fun b => ⟨b, rfl⟩, fun b => b.val, fun _ => rfl, fun _ => rfl⟩
  key := by
    intro _ c _
    change Bool at c
    cases c <;> rfl
  color := fun _ => rfl

def pad (old : Access N l P) (le : n ≤ N) : Access N l (P.pad le) :=
  ⟨old.place, old.unrank, old.key, old.color⟩

private theorem picked {t : ℕ} {S : Slot N t} (ready : Ready S)
    (le : labels N ≤ groups N) (v : Valid N) (i : Fin n) (d : Digit N t) (j : Group N) :
    ((directory ready).pick le (name N (some i) ()) d).val j = symbol v t i.val d j := by
  have h : name N (some i) () = Fin.ofNat (2^labels N) (i.val+1) := by
    simp [name, Printed.digits, Printed.index]
  rw [h]
  rfl

def step {t : ℕ} {Q : Printed (inputs N l)} (old : Access N l Q)
    (S : Slot N t) (ready : Ready S) (le : labels N ≤ groups N) :
    Access N (t :: l) (expand Q S (weight (bits N) l)) where
  place := Equiv.prodCongr old.place (Equiv.punitProd _).symm
  unrank := (Equiv.prodCongr old.unrank (Equiv.arrowCongr old.place (Equiv.refl _))).trans
    (retainedEquiv Q.family (Fin (weight (bits N) l)) S.decode (name N)
      ((directory ready).pick le))
  color := fun c => old.color c.1
  key := by
    intro v c p
    obtain ⟨c,a⟩ := c
    obtain ⟨i,j⟩ := p
    change (flatten N t (weight (bits N) l)
      (((a (old.place.symm (old.place i))).1,()),j,
        ((directory ready).pick le (name N (some (Q.family.key (old.unrank c).val (old.place i))) ())
          (a (old.place.symm (old.place i))).2).val j)).val = _
    rw [Equiv.symm_apply_apply, picked ready le v, old.key v]
    rfl

end Access

/-- Number of symbol lookups to expand a single index, computing every old
    literal once and reusing its label for the whole group. -/
def lookups (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | _ :: l => lookups N l + groups N ^ (l.length + 1)

theorem lookup_bound {N : ℕ} (large : 16 ≤ depth N) {l : List ℕ} (fit : Fits N l) :
    lookups N l ≤ 2 * groups N ^ l.length ∧ 2 * groups N ^ l.length ≤ 2*N := by
  constructor
  · induction l with
    | nil => simp [lookups]
    | cons t l ih =>
      have h := ih fit.tail.1
      have g := (group_bound large).2.1
      rw [lookups, List.length_cons, pow_succ]
      have := Nat.mul_le_mul_left (groups N ^ l.length) (show 2 ≤ groups N by omega)
      omega
  · apply Nat.mul_le_mul_left
    rw [groups, ← pow_mul, mul_comm]
    exact power_bound large ((Nat.le_add_right _ _).trans fit)

#check Access.unrank
#print axioms Access.unrank
#check Access.step
#print axioms Access.step
#check Access.key
#print axioms Access.key
#check lookup_bound
#print axioms lookup_bound
end PartialComposition.Secret.Linear
