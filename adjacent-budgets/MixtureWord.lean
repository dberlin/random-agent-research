module
public import MixtureList

@[expose] public section
namespace Adjacent.Mixture
open Machine Hash
variable {X Y : World} {a b : X → ℕ}

def W (f : ∀ x, Word (a x)) := ∀ ⦃Y : World⦄ (p : Hom Y X) (i : ∀ y, Fin (a (p y))),
  V (fun y => (i y).val) → B (fun y => f (p y) (i y))

variable {f g : ∀ x, Word (a x)}

theorem W.pull (h : W f) (p : Hom Y X) : W (fun y => f (p y)) :=
  fun _ q i hi => h (p.comp q) i hi

theorem W.left {v : ∀ x, Word (a x + b x)} (h : W v) :
    W (fun x => (Hash.split (a x) (b x) (v x)).1) := by
  intro Y p i hi
  exact h p (fun y => Fin.castAdd _ (i y)) hi

theorem W.right {v : ∀ x, Word (a x + b x)} (h : W v) (ha : V a) :
    W (fun x => (Hash.split (a x) (b x) (v x)).2) := by
  intro Y p i hi
  exact h p (fun y => Fin.natAdd _ (i y)) ((p.var ha).add hi)

theorem W.cast (h : W f) (e : ∀ x, a x = b x) : W (fun x => castWord (e x) (f x)) := by
  intro Y p i hi
  exact h p (fun y => Fin.cast (e (p y)).symm (i y)) hi

theorem W.block {v : ∀ x, Word (a x * b x)} (h : W v) (hb : V b)
    (i : ∀ x, Fin (a x)) (hi : V (fun x => (i x).val)) :
    W (fun x => blocks (a x) (b x) (v x) (i x)) := by
  intro Y p j hj
  exact h p (fun y => finProdFinEquiv (i (p y),j y)) (hj.add ((p.var hb).mul (p.var hi)))

theorem W.eq (h : W f) (k : W g) (ha : V a) : R (fun x => f x = g x) := by
  apply R.congr (R.all (Q := fun x i => f x i = g x i) ha ?_)
  · intro x; exact funext_iff.symm
  intro Y p i hi
  exact (h p i hi).eq (k p i hi)

theorem W.tape (h : W f) (ha : V a) : Bits (fun x => tapeOf (f x)) := by
  intro Y p i hi b
  apply R.byLt hi (p.var ha)
  · intro Z q e
    exact (h (p.comp q) (fun z => ⟨_,e z⟩) (q.var hi) b).congr fun z => by
      simp only [tapeOf,dite_eq_left (e z)]; rfl
  intro Z q e
  exact (R.constant (false = b)).congr fun z => by simp [tapeOf,not_lt.mpr (e z)]

theorem W.list (h : W f) (ha : V a) : L (fun x => List.ofFn (f x)) := by
  simpa only [front_tape] using L.tab ha (h.tape ha)

theorem L.word (h : L (fun x => List.ofFn (f x))) : W f := by
  intro Y p i hi b
  exact (h.2 p hi b).congr fun y => by simp [atBit]

theorem W.front {u : X → Tape} (h : Bits u) : W (fun x => Machine.front (a x) (u x)) :=
  fun _ p _ hi => h p hi

theorem R.word {P : ∀ x, Word (a x) → Prop}
    (h : ∀ ⦃Y : World⦄ (p : Hom Y X) (v : ∀ y, Word (a (p y))), W v → R (fun y => P (p y) (v y))) :
    R (fun x => ∃ w, P x w) := by
  apply R.congr (R.guess (P := fun x t => P x (Machine.front (a x) t)) ?_)
  · intro x
    exact ⟨fun ⟨_,e⟩ => ⟨_,e⟩,fun ⟨w,e⟩ => ⟨tapeOf w,by simpa using e⟩⟩
  intro Y p t ht
  exact h p _ (W.front ht)

#print axioms W.block
#print axioms R.word
end Adjacent.Mixture
