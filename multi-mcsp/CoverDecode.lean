module

public import CoverSource
public import ForcedBits
public import NumericUnpair

@[expose] public section
noncomputable section
namespace Multi.CoverScan.Source
open Exec Multi.TM Multi.Hard.Path

abbrev store (x : List Bool) := [x]

/-- The compiler's clock is on *all* tapes. Only the output specification
    refers to well-formed sources. -/
def Produces (f : Source → List Bool) := ∃ F, C List.length store F ∧ ∀ x, F x.raw = f x

def Number (a : Source → ℕ) := ∃ A, U List.length store A ∧ ∀ x, A x.raw = a x

def sizeTape (x : List Bool) := (unpair x).1

def graphTape (x : List Bool) := (unpair (unpair x).2).1

def gateTape (x : List Bool) := (unpair (unpair x).2).2

lemma split_data : C List.length store sizeTape ∧ C List.length store graphTape ∧
    C List.length store gateTape := by
  have input : C List.length store id := C.pick 0 (fun _ => rfl) (Bound.input _)
  obtain ⟨s,t⟩ := Hard.Numeric.projections input
  exact ⟨s,Hard.Numeric.projections t⟩

lemma split_exact (z : Source) :
    tapeEnv (sizeTape z.raw) (graphTape z.raw) = z.ports ∧ graphTape z.raw = z.incidence ∧
    gateTape z.raw = z.payload := by
  simp only [sizeTape,graphTape,gateTape,raw,unpair_pair,ports,and_self]

lemma of_number {a : Source → ℕ} (ha : N ports a) : Number a := by
  obtain ⟨e,he⟩ := ha
  obtain ⟨s,t,_⟩ := split_data
  exact ⟨_,eval_term (tape_ports s t) e,fun z => (congrArg e.eval (split_exact z).1).trans (he z)⟩

lemma gate_number : Number (fun z => z.payload.length / z.layout.h) := by
  obtain ⟨a,ha,h⟩ := of_number height
  refine ⟨_,split_data.2.2.length.op ha .div,fun z => ?_⟩
  simp only [Op.apply,h z,(split_exact z).2.2]

lemma Produces.append {f g : Source → List Bool} (hf : Produces f) (hg : Produces g) :
    Produces (fun z => f z ++ g z) := by
  obtain ⟨_,x,hx⟩ := hf
  obtain ⟨_,y,hy⟩ := hg
  exact ⟨_,appendBits x y,fun z => congrArg₂ List.append (hx z) (hy z)⟩

lemma Number.put {a : Source → ℕ} {f : Source → List Bool} (ha : Number a) (hf : Produces f) :
    Produces (fun z => unary (a z) ++ false :: f z) := by
  obtain ⟨_,x,hx⟩ := ha
  obtain ⟨_,y,hy⟩ := hf
  exact ⟨_,appendBits x.bits (y.cons false),fun z =>
    congrArg₂ List.append (congrArg unary (hx z)) (congrArg (List.cons false) (hy z))⟩

lemma header : Produces (fun z => fields z.n (aux z.n).card z.E.card
    (z.payload.length / z.layout.h) z.layout.h) := by
  have nil : Produces (fun _ => []) := ⟨_,C.nil,fun _ => rfl⟩
  exact (of_number vertices).put ((of_number auxiliaries).put ((of_number edges).put
    (gate_number.put ((of_number height).put nil))))

end Multi.CoverScan.Source
