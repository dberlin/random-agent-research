module
public import MixtureTable

@[expose] public section
namespace Adjacent.Mixture
open Machine StackCode
variable {X Y : World} {r : X → Frames} {l : X → List Bool}

def Ready (r : X → Frames) := D (fun x => (store (r x)).length) ∧
  ∀ i : ℕ, L (fun x => (r x)[i]?.getD [])

theorem Ready.pull (h : Ready r) (p : Hom Y X) : Ready (fun y => r (p y)) :=
  ⟨h.1.pull p,fun i => (h.2 i).pull p⟩

theorem Ready.nil : Ready (X := X) (fun _ => []) :=
  ⟨(V.const 1).d,by intro i; simp only [List.getElem?_nil,Option.getD_none]; exact L.const _⟩

theorem Ready.cons (h : Ready r) (g : L l) : Ready (fun x => l x :: r x) := by
  constructor
  · simp only [length_store_cons]; exact ((((V.const 2).d.mul g.1).add (V.const 2).d).add h.1)
  rintro (_|j)
  · exact g
  exact h.2 j

/-- Even an emit with variable-length pieces can be checked using a table:
the rows are the successive prefixes, so all fit the final output bound. -/
private theorem emit_bound (f : ℕ → List Bool) {i n : ℕ} (h : i ≤ n) :
    ((List.range i).flatMap f).length ≤ ((List.range n).flatMap f).length := by
  induction n,h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => rw [List.range_succ,List.flatMap_append,List.length_append]; omega

theorem fast {f : Fn} (hf : Fast f) (h : Ready r) : L (fun x => f (r x)) := by
  induction hf generalizing X with
  | const w => exact L.const _
  | get i => exact h.2 i
  | append _ _ a b => exact (a h).append (b h)
  | tail _ a => exact (a h).tail
  | size _ a => exact L.replicate (a h).1 true
  | @empty a b c _ _ _ ha hb hc =>
    apply L.localize
    intro Y p P k
    apply ((ha h).1.pull p).bind
    intro Z q v
    apply R.byEq v (V.const 0)
    · intro W u e
      apply k (q.comp u)
      change L (fun w => if a (r (p (q (u w)))) = [] then _ else _)
      have z (w : W) := List.length_eq_zero_iff.mp (e w)
      simp only [z,ite_true]
      exact hb (h.pull ((p.comp q).comp u))
    intro W u e
    apply k (q.comp u)
    have ne (w : W) : a (r (p (q (u w)))) ≠ [] := mt List.length_eq_zero_iff.mpr (e w)
    change L (fun w => if a (r (p (q (u w)))) = [] then _ else _)
    simp only [ne,ite_false]
    exact hc (h.pull ((p.comp q).comp u))
  | @bit a b c _ _ _ ha hb hc =>
    apply L.localize
    intro Y p P k
    apply ((ha h).head.pull p).bind
    intro Z q d e
    apply k q
    change L (fun z => if (a (r (p (q z)))).headD false then _ else _)
    simp only [e]
    cases d
    · exact hc (h.pull (p.comp q))
    exact hb (h.pull (p.comp q))
  | bind _ _ a f => exact f (h.cons (a h))
  | @emit b f tb tf hb hf =>
    obtain ⟨e,le⟩ := (Fast.emit tb tf).bound
    apply L.table (n := fun x => (b (r x)).length)
      (f := fun x i => (List.range i).flatMap (fun j => f (unary j :: r x)))
      (step := fun x i l => l ++ f (unary i :: r x))
      (hb h).1 ((h.1.add (V.const 2).d).pow e)
    · exact fun x _ hi => (emit_bound _ hi).trans (le (r x))
    · exact L.const []
    · intro x i; simp [List.range_succ]
    intro Y p i v l hl
    exact hl.append (hf ((h.pull p).cons (L.replicate v.d true)))
  | @loop b a f _ _ _ le hb ha hf =>
    obtain ⟨e,le⟩ := le
    apply L.table (n := fun x => (b (r x)).length)
      (f := fun x i => (fun w => f (w :: r x))^[i] (a (r x)))
      (step := fun x _ l => f (l :: r x))
      (hb h).1 ((h.1.add (V.const 2).d).pow e)
    · exact fun x => le (r x)
    · exact ha h
    · intro x i; rw [Function.iterate_succ_apply']
    intro Y p i v l hl
    exact hf ((h.pull p).cons hl)

#print axioms fast
end Adjacent.Mixture
