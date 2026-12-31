module

public import QueryUnique

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Samples
open Finset
open scoped Classical
variable {I J A : Type}

/-- An actual finite colored list. Different occurrences may have the
    same literals. The address is injective inside each term. -/
structure ListWitness (I : Type) (width : ℕ) (T : Type) where
  key : T → (Fin width ↪ I)
  value : T → Cube (Fin width)
  color : T → Bool

variable {T : Type} {k : ℕ}

def ListWitness.describes (D : ListWitness I k T) (f : Promise (Cube I)) :=
  ∀ x b, f x = some b ↔ ∃ t, (∀ i, x (D.key t i) = D.value t i) ∧ D.color t = b ∧
    ∀ u, (∀ i, x (D.key u i) = D.value u i) → u = t

/-- Term names are the original event and a satisfying assignment to
    that event's tested coordinates. -/
abbrev term (g : Cube (Fin k) → A) (q : Bool × J → A) :=
  {p : (Bool × J) × Cube (Fin k) // q p.1 = g p.2}

def expand (g : Cube (Fin k) → A) (q : Bool × J → A) (e : J → (Fin k ↪ I)) :
    ListWitness I k (term g q) where
  key t := e t.val.1.2
  value t := t.val.2
  color t := t.val.1.1

lemma term_count [Fintype J] (g : Cube (Fin k) → A) (q : Bool × J → A) :
    Fintype.card (term g q) ≤ 2*Fintype.card J * 2^k := by
  have le := Fintype.card_le_of_injective (fun t : term g q => t.val) Subtype.val_injective
  simpa only [Fintype.card_prod,Fintype.card_bool,Cube,Fintype.card_fun,Fintype.card_fin] using le

theorem expansion (g : Cube (Fin k) → A) (q : Bool × J → A) (e : J → (Fin k ↪ I)) :
    (expand g q e).describes (result (fun x p => g (x ∘ e p.2)) q) := by
  intro x b
  rw [legal]
  let name (p : Bool × J) (h : q p = g (x ∘ e p.2)) : term g q := ⟨(p,x ∘ e p.2),h⟩
  have hit (u : term g q) (h : ∀ i, x ((expand g q e).key u i) = (expand g q e).value u i) :
      q u.val.1 = g (x ∘ e u.val.1.2) := u.property.trans (congrArg g (funext h).symm)
  constructor
  · rintro ⟨j,hj,c,one⟩
    refine ⟨name j hj,fun _ => rfl,c,fun u hu => ?_⟩
    apply Subtype.ext
    apply Prod.ext (one _ (hit u hu))
    change u.val.2 = x ∘ e j.2
    rw [← one _ (hit u hu)]
    exact (funext hu).symm
  · rintro ⟨u,hu,c,one⟩
    exact ⟨u.val.1,hit u hu,c,fun p hp => congrArg (fun v : term g q => v.val.1)
      (one (name p hp) (fun _ => rfl))⟩

end PartialComposition.Quantum.Samples
