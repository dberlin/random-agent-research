module
public import CubeDegree
@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset

/-- A bad point in every fiber gives at least as many bad points as assignments off `S`. -/
theorem cube_failures {N : ℕ} (S : Finset (Fin N)) (Bad : Cube (Fin N) → Prop)
    [DecidablePred Bad]
    (cover : ∀ y : Cube (Fin N), ∃ x, Bad x ∧ ∀ i, i ∉ S → x i = y i) :
    2 ^ (N - S.card) ≤ (Finset.univ.filter Bad).card := by
  let restrict : ↥(univ.filter Bad) → Cube ↥(Sᶜ) := fun x i => x.val i.val
  have onto : Function.Surjective restrict := by
    intro z
    let y : Cube (Fin N) := fun i => if h : i ∈ Sᶜ then z ⟨i, h⟩ else false
    obtain ⟨x, hx, agree⟩ := cover y
    refine ⟨⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩, ?_⟩
    funext i
    exact (agree i.val (mem_compl.mp i.property)).trans (dite_eq_left i.property)
  simpa only [Cube, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Finset.card_compl, Fintype.card_fin] using Fintype.card_le_of_surjective restrict onto

/-- Fixing the coordinates outside `S` does not increase total degree. -/
theorem override_degree {N d : ℕ} (S : Finset (Fin N)) (y : Cube (Fin N))
    {p : Cube (Fin N) → ℝ} (deg : Deg (ordinary _).coord d p) :
    Deg (ordinary _).coord d (fun z => p (fun i => if i ∈ S then z i else y i)) := by
  let f : Cube (Fin N) → Cube (Fin N) := fun z i => if i ∈ S then z i else y i
  have coord (i : Fin N) : Deg (ordinary _).coord 1 (fun z => (ordinary _).coord i (f z)) := by
    change Deg (ordinary _).coord 1 (fun z => sgn (if i ∈ S then z i else y i))
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi]; exact Deg.var i
    · simp only [ite_eq_right hi]; exact Deg.constant _
  simpa only [Nat.mul_one] using deg.subst f coord

#check cube_failures
#check override_degree
#print axioms cube_failures
#print axioms override_degree
end PartialComposition.Secret.Linear
