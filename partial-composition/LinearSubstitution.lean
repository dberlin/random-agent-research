module
public import LinearExtension

@[expose] public section
namespace PartialComposition.Secret.Linear
open scoped Classical
noncomputable section

variable {I J L W R T A S : Type} [Fintype L] [DecidableEq S]

/-- Replace each old literal by the OR of compatible binary patterns over all rows. -/
def substituted (β : A → Bool) (read : (T → Bool) → S) (label : Option I → Unit → S)
    (wire : Family.Bits R Unit T A → J) (x : Cube J) : Cube I :=
  fun i => decide (∃ r : R, ∃ b : T → Bool, read b = label (some i) () ∧
    ∀ t, ∃ a, β a = b t ∧ x (wire ((r,()),t,a)) = true)

omit [Fintype L] in
theorem remap_color (F : Family I L W) (u : I → J) (x : Cube J) (s : Bool) :
    (F.remap u).colorOr s x ↔ F.colorOr s (x ∘ u) := Iff.rfl

/-- Distributing the literal replacements gives exactly the expanded DNF,
    without a promise on the input or an injectivity condition on the wires. -/
theorem substitute_color (F : Family I L W) (decode : (T → A) → S)
    (β : A → Bool) (read : (T → Bool) → S) (hb : ∀ x, decode x = read (β ∘ x))
    (label : Option I → Unit → S) (wire : Family.Bits R Unit T A → J)
    (x : Cube J) (s : Bool) :
    ((F.expand R decode label).remap wire).colorOr s x ↔
      F.colorOr s (substituted β read label wire x) := by
  rw [remap_color]
  constructor
  · rintro ⟨⟨w,r,a⟩, ⟨used,hits⟩,color⟩
    simp only [Family.expand, Bool.and_eq_true, decide_eq_true_eq] at used
    refine ⟨w, ⟨used.1, fun l => ?_⟩, color⟩
    simp only [substituted, decide_eq_true_eq]
    exact ⟨r l, β ∘ a l (), (hb _).symm.trans (used.2 l ()),
      fun t => ⟨a l () t, rfl, hits (l,(),t)⟩⟩
  · rintro ⟨w, ⟨used,hits⟩,color⟩
    simp only [substituted, decide_eq_true_eq] at hits
    choose r b labels bits using hits
    choose a pattern onWire using bits
    refine ⟨(w,r,fun l _ => a l), ⟨?_,fun i => onWire i.1 i.2.2⟩, color⟩
    simp only [Family.expand, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨used, fun l _ => ?_⟩
    exact (hb _).trans ((congrArg read (funext (pattern l))).trans (labels l))

#check substituted
#print axioms substituted
#check remap_color
#print axioms remap_color
#check substitute_color
#print axioms substitute_color
end
end PartialComposition.Secret.Linear
