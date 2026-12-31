module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace DenseHC

abbrev DGraph (V : Type) := V → V → Prop

/-- Every successor-closed predicate containing a vertex holds everywhere. -/
def OneCycle {V : Type} (f : V → V) : Prop :=
  ∀ P : V → Prop, (∀ i, P i → P (f i)) → ∀ i, P i → ∀ j, P j

def Tour {V : Type} (G : DGraph V) (f : V → V) : Prop :=
  (∀ i, G i (f i)) ∧ OneCycle f

def Hamiltonian {V : Type} (G : DGraph V) : Prop := ∃ f, Tour G f

def SameDegrees {V : Type} [Fintype V] (G H : DGraph V) : Prop :=
  ∀ v, Nat.card {u // G v u} = Nat.card {u // H v u} ∧
    Nat.card {u // G u v} = Nat.card {u // H u v}

variable {V : Type} {f : V → V}

theorem OneCycle.surj (h : OneCycle f) : Function.Surjective f := by
  intro v
  exact h (fun j => ∃ i, f i = j) (fun i _ => ⟨i, rfl⟩) (f v) ⟨v, rfl⟩ v

theorem OneCycle.inj [Finite V] (h : OneCycle f) : Function.Injective f :=
  (Finite.injective_iff_surjective).mpr h.surj

theorem OneCycle.noPair (h : OneCycle f) {i j k : V} (hi : f i = j) (hj : f j = i)
    (ki : k ≠ i) (kj : k ≠ j) : False := by
  have hs : ∀ x, x = i ∨ x = j → f x = i ∨ f x = j := by
    rintro _ (rfl | rfl)
    · exact Or.inr hi
    · exact Or.inl hj
  exact (h _ hs i (Or.inl rfl) k).elim ki kj

/-- It suffices to propagate a closed predicate from an anchor when every
    nonempty closed set contains that anchor. -/
theorem oneCycle_of_anchor (v : V)
    (forward : ∀ P : V → Prop, (∀ i, P i → P (f i)) → P v → ∀ i, P i)
    (backward : ∀ P : V → Prop, (∀ i, P i → P (f i)) → ∀ i, P i → P v) :
    OneCycle f := by
  intro P hs i hi
  exact forward P hs (backward P hs i hi)

end DenseHC
