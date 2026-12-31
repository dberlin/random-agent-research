module

public import EntangledExpansion

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Entangled
open scoped Matrix

/-- Interactive finite pure-state communication. The fixed joint input
    state may be arbitrarily entangled. Local input-dependent isometries
    are free. Only a change in ownership of a qubit costs communication. -/
inductive Reach (X Y : Type) {A B : Type} [Fintype A] [Fintype B] (v : Matrix A B ℂ) :
    ∀ {C D : Type} [Fintype C] [Fintype D], ℕ → (X → Y → Matrix C D ℂ) → Prop where
  | start (unit : mass v = 1) : Reach X Y v 0 (fun _ _ => v)
  | alice {C D E : Type} [Fintype C] [Fintype D] [Fintype E] {c : ℕ}
      {ψ : X → Y → Matrix C D ℂ} (past : Reach X Y v c ψ)
      (U : X → Matrix E C ℂ) (ok : ∀ x, Gate (U x)) :
      Reach X Y v c (fun x y => U x * ψ x y)
  | bob {C D E : Type} [Fintype C] [Fintype D] [Fintype E] {c : ℕ}
      {ψ : X → Y → Matrix C D ℂ} (past : Reach X Y v c ψ)
      (V : Y → Matrix E D ℂ) (ok : ∀ y, Gate (V y)) :
      Reach X Y v c (fun x y => ψ x y * (V y)ᵀ)
  | toBob {C D : Type} [Fintype C] [Fintype D] {c : ℕ}
      {ψ : X → Y → Matrix (C × Bool) D ℂ} (past : Reach X Y v c ψ) :
      Reach X Y v (c+1) (fun x y => wire (ψ x y))
  | toAlice {C D : Type} [Fintype C] [Fintype D] {c : ℕ}
      {ψ : X → Y → Matrix C (D × Bool) ℂ} (past : Reach X Y v c ψ) :
      Reach X Y v (c+1) (fun x y => (wire (ψ x y)ᵀ)ᵀ)

variable {X Y A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {v : Matrix A B ℂ} {c : ℕ} {ψ : X → Y → Matrix C D ℂ}

theorem Reach.expansion (h : Reach X Y v c ψ) :
    mass v = 1 ∧ (∀ x y, mass (ψ x y) = 1) ∧ Expansion v c ψ := by
  induction h with
  | start unit => exact ⟨unit,fun _ _ => unit,initial _⟩
  | alice _ U ok ih =>
    exact ⟨ih.1,fun x y => ((ok x).left _).trans (ih.2.1 x y),ih.2.2.left U (fun x => (ok x).short)⟩
  | bob _ V ok ih =>
    exact ⟨ih.1,fun x y => ((ok y).right _).trans (ih.2.1 x y),ih.2.2.right V (fun y => (ok y).short)⟩
  | toBob _ ih => exact ⟨ih.1,fun x y => (wire_mass _).trans (ih.2.1 x y),ih.2.2.transfer⟩
  | toAlice _ ih =>
    refine ⟨ih.1,?_,ih.2.2.receive⟩
    intro x y
    rw [mass_flip,wire_mass,mass_flip,ih.2.1]

end PartialComposition.Pattern.Entangled
