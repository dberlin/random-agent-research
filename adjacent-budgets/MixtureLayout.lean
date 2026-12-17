module
public import MixtureWord
public import Reverse

@[expose] public section
namespace Adjacent.Mixture
open Layout Hash Decision
variable {X : World} {s : X → ℕ}

theorem V.height (hs : V s) : V (fun x => Layout.height (s x)) :=
  hs.add (((V.const 64).mul (hs.add (.const 2))).clog)

theorem V.header (hs : V s) : V (fun x => Layout.header (s x)) :=
  (((V.const 2).mul hs.clog).add (hs.height.add (.const 1)).clog).add
    (hs.height.mul (((V.const 2).mul hs).add (.const 1)))

theorem V.raw (hs : V s) : V (fun x => rawBits (s x)) :=
  ((hs.mul hs.height).add (hs.mul hs.height)).add hs.height

theorem V.length (hs : V s) : V (fun x => Reverse.length (s x)) := by
  have t := (V.const 2).mul hs
  exact hs.header.add (t.raw.add ((V.const 1).add (((t.height.add (.const 1)).clog).add t.clog)))

/-- The stored rectangles have shape s × height s as a bit count, but
row indexing in the verifier uses height s rows of s bits. -/
private theorem rows {w : ∀ x, Word (s x * height (s x))} (hs : V s) (hw : W w)
    {Y : World} (p : Hom Y X) (i : ∀ y, Fin (height (s (p y)))) (hi : V (fun y => (i y).val)) :
    W (fun y => blocks _ _ (castWord (Nat.mul_comm (s (p y)) (height (s (p y))))
      (w (p y))) (i y)) := by
  have h := hw.cast (b := fun x => height (s x) * s x) (fun _ => Nat.mul_comm ..)
  exact (h.pull p).block (p.var hs) i hi

/-- Each projected bit of the real uniform sampler can be addressed by
one printed index. Neither the witness nor the assignment selects an offset. -/
theorem layout {u : ∀ x, Word (Reverse.length (s x))} (hs : V s) (hu : W u) :
    W (fun x => (Reverse.pack _ (u x)).1) ∧
    (∀ ⦃Y : World⦄ (p : Hom Y X) (i : ∀ y, Fin (height (2*s (p y)))),
      V (fun y => (i y).val) → W (fun y => (Reverse.pack _ (u (p y))).2.1.1.1 (i y))) ∧
    W (fun x => (Reverse.pack _ (u x)).2.1.2) ∧
    B (fun x => finTwoEquiv (Reverse.pack _ (u x)).2.2.1) ∧
    W (fun x => (Reverse.pack _ (u x)).2.2.2.1) ∧
    W (fun x => (Reverse.pack _ (u x)).2.2.2.2) := by
  have t := (V.const 2).mul hs
  have m := t.mul t.height
  unfold Reverse.length at hu
  have rest := hu.right hs.header
  have raw := rest.left
  have code := rest.right t.raw
  have labels := code.right (V.const 1)
  unfold rawBits at raw
  have rect := raw.left
  refine ⟨hu.left,fun _ p i hi => rows t rect.left p i hi,
    raw.right (m.add m),?_,
    labels.left,labels.right (t.height.add (.const 1)).clog⟩
  have bit := code.left (ident X) (fun _ => 0) (V.const 0)
  change B (fun x => finTwoEquiv (finTwoEquiv.symm _))
  simp only [Equiv.apply_symm_apply]
  exact bit

#print axioms V.length
#print axioms layout
end Adjacent.Mixture
