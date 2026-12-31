module

public import SharedCircuit

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Classical Finset

variable {D A : Type} [Fintype D] {a p a' p' : ℕ}

private def input (D A : Type) : Wire D A := fun _ => guard A

private def allInput (W : Finset (Wire D A)) : Ports W D :=
  ⟨input D A,fun _ => input D A,.inl ⟨_,.inl rfl,rfl⟩,fun _ => .inl ⟨_,.inl rfl,rfl⟩⟩

private theorem keep {W : Finset (Wire D A)} {f g : Wire D A} (ok : Available W f) :
    Available (insert g W) f := ok.imp_right (mem_insert_of_mem ·)

private def ordinary (g : Generator D A a p) : Generator D A (a+1) p :=
  ⟨_,.conj g.circuit g.ready g.ready,g.out,keep g.ready⟩

private def query (g : Generator D A a p) : Generator D A a (p+1) :=
  ⟨_,.plain g.circuit (allInput _),g.out,keep g.ready⟩

/-- A budget of at most a gates and p probes is enough: the spare probes
    take the actual guard wire on every port. No constant gates are needed. -/
theorem Generator.pad (g : Generator D A a p) (ha : a ≤ a') (hp : p ≤ p') :
    ∃ g' : Generator D A a' p', g'.out = g.out := by
  induction hp with
  | refl =>
    induction ha with
    | refl => exact ⟨g,rfl⟩
    | step _ ih =>
      obtain ⟨h,eq⟩ := ih
      exact ⟨ordinary h,eq⟩
  | step _ ih =>
    obtain ⟨h,eq⟩ := ih
    exact ⟨query h,eq⟩

end Multi.OracleReplay
