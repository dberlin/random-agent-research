module
public import MixtureWord
public import StackCompiler

@[expose] public section
namespace Adjacent.Mixture
open Formula Machine Printable

def primary : World where
  carrier := Σ n, Word n
  env := fun z => [z.1]
  hold := fun z t => ∀ i, t i.val = z.2 i

theorem input_size : V (X := primary) Sigma.fst := ⟨_,Numeric.get 0,fun _ => rfl⟩

theorem input_word : W (X := primary) Sigma.snd := by
  intro X p i hi b
  apply R.literal b hi
  intro x t ht
  exact iff_of_eq (congrArg (· = b) ((p.hold x t ht) (i x)).symm)

/-- Instantiation at `[n]` leaves the first n variables to the primary input;
all remaining variables are existential, including intermediate table wires. -/
theorem uniform_printer {P : DistNP.Predicate}
    (h : R (X := primary) (fun z => P z.1 z.2)) : DistNP.NP P := by
  have pool : Pool (X := primary) (fun z i => z.1+i) :=
    fun _ p _ hi => (p.var input_size).add hi
  obtain ⟨F,hF,sem⟩ := h (ident primary) pool
  obtain ⟨p,e,print⟩ := Prints.program hF
  refine ⟨p,e,fun n => F [n],fun n => ⟨print n,fun x => ?_⟩⟩
  rw [language_iff]
  constructor
  · intro yes
    obtain ⟨w,hw⟩ := (sem ⟨n,x⟩).1 yes
    let t := fun i : ℕ => if h : i < n then x ⟨i,h⟩ else w (i-n)
    have ok : ∀ i : Fin n, t i.val = x i := fun i => by simp [t]
    exact ⟨t,ok,hw t ok (fun i => by simp [t])⟩
  rintro ⟨t,ok,sat⟩
  exact (sem ⟨n,x⟩).2 t ok sat

#print axioms uniform_printer
end Adjacent.Mixture
