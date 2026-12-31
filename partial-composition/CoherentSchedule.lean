module

public import CoherentWire

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Entangled.Coherent
open Private
open scoped Matrix

/-- A finite list of operations, chosen before the seed. Each branch may
    use its own initial entanglement, registers and isometries. The sequence
    of transfer directions, not just the number of transfers, is common. -/
inductive Together (X Y T : Type) : ∀ {A B : T → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)],
    ℕ → (∀ i, X → Y → Matrix (A i) (B i) ℂ) → Prop where
  | start {A B : T → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
      (v : ∀ i, Matrix (A i) (B i) ℂ) (unit : ∀ i, mass (v i) = 1) :
      Together X Y T 0 (fun i _ _ => v i)
  | alice {A B C : T → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
      {c : ℕ} {ψ : ∀ i, X → Y → Matrix (A i) (B i) ℂ} (past : Together X Y T c ψ)
      (U : ∀ i, X → Matrix (C i) (A i) ℂ) (ok : ∀ i x, Gate (U i x)) :
      Together X Y T c (fun i x y => U i x * ψ i x y)
  | bob {A B C : T → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
      {c : ℕ} {ψ : ∀ i, X → Y → Matrix (A i) (B i) ℂ} (past : Together X Y T c ψ)
      (U : ∀ i, Y → Matrix (C i) (B i) ℂ) (ok : ∀ i y, Gate (U i y)) :
      Together X Y T c (fun i x y => ψ i x y * (U i y)ᵀ)
  | toBob {A B : T → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
      {c : ℕ} {ψ : ∀ i, X → Y → Matrix (A i × Bool) (B i) ℂ} (past : Together X Y T c ψ) :
      Together X Y T (c+1) (fun i x y => wire (ψ i x y))
  | toAlice {A B : T → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
      {c : ℕ} {ψ : ∀ i, X → Y → Matrix (A i) (B i × Bool) ℂ} (past : Together X Y T c ψ) :
      Together X Y T (c+1) (fun i x y => (wire (ψ i x y)ᵀ)ᵀ)

variable {X Y T : Type} {A B : T → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {c : ℕ} {ψ : ∀ i, X → Y → Matrix (A i) (B i) ℂ}

lemma Together.branch (h : Together X Y T c ψ) (i : T) :
    ∃ (L R : Type) (_ : Fintype L) (_ : Fintype R) (v : Matrix L R ℂ), Reach X Y v c (ψ i) := by
  induction h with
  | start v unit => exact ⟨_,_,_,_,v i,.start (unit i)⟩
  | alice _ U ok ih =>
    obtain ⟨L,R,l,r,v,g⟩ := ih
    exact ⟨L,R,l,r,v,g.alice (U i) (ok i)⟩
  | bob _ U ok ih =>
    obtain ⟨L,R,l,r,v,g⟩ := ih
    exact ⟨L,R,l,r,v,g.bob (U i) (ok i)⟩
  | toBob _ ih =>
    obtain ⟨L,R,l,r,v,g⟩ := ih
    exact ⟨L,R,l,r,v,g.toBob⟩
  | toAlice _ ih =>
    obtain ⟨L,R,l,r,v,g⟩ := ih
    exact ⟨L,R,l,r,v,g.toAlice⟩

open scoped Classical

/-- Coherent simulation in the original protocol model, with no new wires. -/
theorem Together.run [Fintype T] (h : Together X Y T c ψ) (μ : Coins T) :
    ∃ (L R : Type) (_ : Fintype L) (_ : Fintype R) (v : Matrix L R ℂ),
      Reach X Y v c (fun x y => state μ (fun i => ψ i x y)) := by
  induction h with
  | start v unit => exact ⟨_,_,_,_,state μ v,.start (normalized μ v unit)⟩
  | alice _ U ok ih =>
    obtain ⟨L,R,l,r,v,g⟩ := ih
    refine ⟨L,R,l,r,v,?_⟩
    simpa only [left] using g.alice (fun x => Matrix.blockDiagonal' fun i => U i x)
      (fun x => control _ (fun i => ok i x))
  | bob _ U ok ih =>
    obtain ⟨L,R,l,r,v,g⟩ := ih
    refine ⟨L,R,l,r,v,?_⟩
    simpa only [right] using g.bob (fun y => Matrix.blockDiagonal' fun i => U i y)
      (fun y => control _ (fun i => ok i y))
  | toBob _ ih =>
    obtain ⟨L,R,l,r,v,g⟩ := ih
    exact ⟨L,R,l,r,v,send μ g⟩
  | toAlice _ ih =>
    obtain ⟨L,R,l,r,v,g⟩ := ih
    exact ⟨L,R,l,r,v,receive μ g⟩

end PartialComposition.Pattern.Entangled.Coherent
