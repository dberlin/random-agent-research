module
public import MixtureBound
public import FastTools

@[expose] public section
namespace Adjacent.Mixture
open StackCode
variable {X Y : World} {a b : X → ℕ}

theorem D.localize (h : ∀ ⦃Y : World⦄ (p : Hom Y X) {P : Y → Prop},
    (∀ ⦃Z : World⦄ (q : Hom Z Y), D (fun z => a (p (q z))) → R (fun z => P (q z))) → R P) : D a :=
  fun _ p _ k => h p fun _ q g => g.bind (fun _ u v => k (q.comp u) v)

theorem D.eq (ha : D a) (hb : D b) : R (fun x => a x = b x) := by
  apply ha.bind; intro Y p v
  apply (hb.pull p).bind; intro Z q w
  exact (q.var v).eq w

theorem D.add (ha : D a) (hb : D b) : D (fun x => a x + b x) := by
  intro Y p P k
  apply (ha.pull p).bind; intro Z q v
  apply (hb.pull (p.comp q)).bind; intro W u w
  exact k (q.comp u) ((u.var v).add w)

theorem D.mul (ha : D a) (hb : D b) : D (fun x => a x * b x) := by
  intro Y p P k
  apply (ha.pull p).bind; intro Z q v
  apply (hb.pull (p.comp q)).bind; intro W u w
  exact k (q.comp u) ((u.var v).mul w)

theorem D.pow (ha : D a) (e : ℕ) : D (fun x => a x ^ e) := by
  intro Y p P k
  apply (ha.pull p).bind; intro Z q v
  exact k q (v.pow e)

theorem D.sub (ha : D a) (hb : D b) : D (fun x => a x - b x) := by
  intro Y p P k
  apply (ha.pull p).bind; intro Z q v
  apply (hb.pull (p.comp q)).bind; intro W u w
  exact k (q.comp u) ((u.var v).sub w)

theorem Bits.pull {f : X → Tape} (h : Bits f) (p : Hom Y X) : Bits (fun y => f (p y)) :=
  fun _ q _ hi => h (p.comp q) hi

def atBit (l : List Bool) (i : ℕ) := l[i]?.getD false

def L (l : X → List Bool) := D (fun x => (l x).length) ∧ Bits (fun x => atBit (l x))
variable {l m : X → List Bool}

theorem L.pull (h : L l) (p : Hom Y X) : L (fun y => l (p y)) :=
  ⟨h.1.pull p,h.2.pull p⟩

theorem L.localize (h : ∀ ⦃Y : World⦄ (p : Hom Y X) {P : Y → Prop},
    (∀ ⦃Z : World⦄ (q : Hom Z Y), L (fun z => l (p (q z))) → R (fun z => P (q z))) → R P) : L l := by
  constructor
  · apply D.localize; intro Y p P k
    exact h p (fun _ q g => k q g.1)
  intro Y p i hi b
  exact h p (fun _ q g => g.2 (ident _) (q.var hi) b)

theorem L.eq (h : L l) (g : L m) : R (fun x => l x = m x) := by
  apply h.1.bind; intro Y p n
  have test := R.all (Q := fun y i => atBit (l (p y)) i.val = atBit (m (p y)) i.val) n (by
    intro Z q i hi
    exact B.eq (h.2 (p.comp q) hi) (g.2 (p.comp q) hi))
  apply (((h.1.eq g.1).pull p).and test).congr
  intro y
  constructor
  · rintro ⟨len,e⟩
    apply List.ext_getElem len
    intro i hi hi'
    simpa only [atBit,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',Option.getD_some]
      using e ⟨i,hi⟩
  exact fun e => by simp [e]

theorem L.const (w : List Bool) : L (X := X) (fun _ => w) := by
  refine ⟨(V.const _).d,?_⟩
  intro Y p i hi b
  induction w generalizing Y with
  | nil => exact R.constant (false = b)
  | cons c xs ih =>
    apply R.byEq hi (V.const 0)
    · intro Z q e
      simp only [e,atBit,List.getElem?_cons_zero,Option.getD_some]
      exact R.constant _
    intro Z q ne
    apply R.congr (ih (p.comp q) ((q.var hi).sub (.const 1)))
    intro z
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne z)
    simp [atBit,hk]

theorem L.append (h : L l) (g : L m) : L (fun x => l x ++ m x) := by
  constructor
  · simp only [List.length_append]; exact h.1.add g.1
  intro Y p i hi b
  apply (h.1.pull p).bind; intro Z q n
  apply R.byLt (q.var hi) n
  · intro W u e
    exact (h.2 ((p.comp q).comp u) (u.var (q.var hi)) b).congr fun w => by
      simp only [atBit,List.getElem?_append_left (e w)]; rfl
  intro W u e
  exact (g.2 ((p.comp q).comp u) (u.var ((q.var hi).sub n)) b).congr fun w => by
    simp only [atBit,List.getElem?_append_right (e w)]; rfl

theorem L.tail (h : L l) : L (fun x => (l x).tail) := by
  constructor
  · simp only [List.length_tail]; exact h.1.sub (V.const _).d
  intro Y p i hi b
  exact (h.2 p (hi.add (.const 1)) b).congr fun y => by simp [atBit]

theorem L.head (h : L l) : B (fun x => (l x).headD false) := fun b =>
  (h.2 (ident X) (.const 0) b).congr fun x => by
    change atBit (l x) 0 = b ↔ (l x).headD false = b
    cases l x <;> rfl

theorem L.tab {w : X → Tape} (hn : V a) (h : Bits w) :
    L (fun x => List.ofFn (Machine.front (a x) (w x))) := by
  constructor
  · simp only [List.length_ofFn]; exact hn.d
  intro Y p i hi b
  apply R.byLt hi (p.var hn)
  · intro Z q e
    exact (h (p.comp q) (q.var hi) b).congr fun z => by
      have lt : i (q z) < (List.ofFn (Machine.front (a (p (q z))) (w (p (q z))))).length := by
        simpa only [List.length_ofFn] using e z
      simp only [atBit,List.getElem?_eq_getElem lt,List.getElem_ofFn,Machine.front,Option.getD_some]; rfl
  intro Z q e
  apply R.congr (R.constant (false = b))
  intro z
  have le : (List.ofFn (Machine.front (a (p (q z))) (w (p (q z))))).length ≤ i (q z) := by
    simpa only [List.length_ofFn] using e z
  simp only [atBit,List.getElem?_eq_none le,Option.getD_none]

theorem L.replicate (ha : D a) (b : Bool) : L (fun x => List.replicate (a x) b) := by
  refine ⟨by simp only [List.length_replicate]; exact ha,?_⟩
  intro Y p i hi c
  apply (ha.pull p).bind; intro Z q n
  apply R.byLt (q.var hi) n
  · intro W u e
    exact (R.constant (b = c)).congr fun w => by simp [atBit,e w]
  intro W u e
  exact (R.constant (false = c)).congr fun w => by simp [atBit,not_lt.mpr (e w)]

#print axioms L.append
#print axioms L.tab
end Adjacent.Mixture
