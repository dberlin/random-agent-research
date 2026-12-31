module

public import JointComposition
public import ResidualDegree
public import SliceGap

@[expose] public section
noncomputable section
namespace PartialComposition.JointProfile
open Weighted Weighted.Residual RoundingProfile Real
open scoped Classical
variable {n m : ℕ} {J : Fin n → Type} [∀ i, Fintype (J i)] {g : ∀ i, Promise (Cube (J i))}

private lemma empty_family {V : Fin 0 → Type} [Fintype (Sigma V)] [Fintype (Blocks V)]
    (F : Promise (Blocks V)) :
    degree (blocks V) F = 0 := by
  obtain ⟨p,_,bound,legal⟩ := optimal (blocks V) F
  have h := minimum (B := blocks V) (f := F) ⟨exactDegree (blocks V) p,bound,legal⟩
  have eq : Fintype.card (Sigma V) = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun i => Fin.elim0 i.1⟩
  rw [eq] at h
  exact Nat.eq_zero_of_le_zero h

/-- The composition clause with the intrinsic joint profile of every
    optimum residual approximant. No completeness or layering required.
    An empty residual input set has degree zero under both conventions. -/
theorem residual (e : Fin m ≃ Active g) (f : Promise (Cube (Fin n))) :
    let F := outer e f
    let w := fun i => bdeg (inner e i)
    ∃ d, IsLeast (outerApprox w F) d ∧
      degree (blocks J) (composition f g) ≤ degree (blocks J) (wildcard f g) ∧
      (degree (blocks J) (wildcard f g):ℝ) ≤ 3*(148*constant*d*log (log (4+(m:ℝ)))) ∧
      ∀ p, Budget w bit d p → (∀ x, |p x| ≤ 1) →
        (∀ x b, F x = some b → 1/3 ≤ sgn b*p x) → 0 < d →
        (degree (blocks J) (wildcard f g):ℝ) ≤ 3*(jointConstant*d*log (2*intrinsicPrice w d p)) := by
  intro F w
  have cmp := degree_mono (blocks J) (composition_le_wildcard f g)
  have pos (i) : 0 < w i := Unbounded.bdeg_pos (e i).property
  have l : ∃ d, IsLeast (outerApprox w F) d :=
    ⟨_,(parity_degree_iff w pos F _).mp le_rfl,fun d hd => (parity_degree_iff w pos F d).mpr hd⟩
  obtain ⟨d,least⟩ := l
  refine ⟨d,least,cmp,?_⟩
  rw [(degree_reduction e f).1]
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · rw [empty_family,Nat.cast_zero]
    have zero : 0 ∈ outerApprox w F := by
      apply (parity_degree_iff w pos F _).mp
      exact le_of_eq (empty_family _)
    have eq := Nat.eq_zero_of_le_zero (least.2 zero)
    subst d
    simp
  have size : 0 < Fintype.card (Fin m) := by simpa using hm
  constructor
  · obtain ⟨p,hp,u,v⟩ := least.1
    have le := composition_budget F (inner e) pos size p hp u v
    rw [Fintype.card_fin] at le
    exact le
  · intro p hp u v hd
    exact (composition_joint F (inner e) pos size hd p hp u v).2

end PartialComposition.JointProfile
