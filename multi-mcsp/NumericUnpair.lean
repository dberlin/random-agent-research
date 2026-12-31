module

public import TMWriter
import all TMWriter

@[expose] public section
namespace Multi.Hard.Numeric
open Multi.TM

/-- Decode a pair of binary words. The two terms scan the delimiter,
    count the unary header and take or drop the indicated number of bits. -/
lemma projections {X : Type} {m : X → ℕ} {Γ : X → Store} {f : X → List Bool} (h : C m Γ f) :
    C m Γ (fun z => (unpair (f z)).1) ∧ C m Γ (fun z => (unpair (f z)).2) := by
  let v := fun z i => peel (f z) i
  have acc := C.acc (Γ:=Γ) f v ((h.bound.pull (fun y : StepsOf f => y.1)).mono fun _ => peel_bound _ _)
  have tail : C m Γ (fun z => rest (f z)) :=
    (h.fold v h (acc.cond (some true) acc.tail acc)).tail
  have len : U m Γ (fun z => Multi.TM.width (f z)) :=
    (h.length.op tail.length .sub).op (U.const 1) .sub
  exact ⟨(tail.reverse.drop (tail.length.op len .sub)).reverse,tail.drop len⟩

end Multi.Hard.Numeric
