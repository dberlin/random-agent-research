module

public import CoherentSchedule

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Entangled.Coherent
open Private
open scoped Matrix Classical
variable {X Y T : Type} {c : ℕ} {p : T → X → Y → ℝ}

/-- Shared classical selection among protocols with a common communication
    schedule and output party. No lower bound is imposed on branch success. -/
def Shared (c : ℕ) (p : T → X → Y → ℝ) : Prop :=
  ∃ (A B : T → Type) (_ : ∀ i, Fintype (A i)) (_ : ∀ i, Fintype (B i))
    (ψ : ∀ i, X → Y → Matrix (A i) (B i) ℂ), Together X Y T c ψ ∧
    ((∃ d : ∀ i, X → A i → Bool, ∀ i x y, p i x y = observe (d i x) (ψ i x y)) ∨
     (∃ d : ∀ i, Y → B i → Bool, ∀ i x y, p i x y = observe (d i y) (ψ i x y)ᵀ))

lemma Shared.branch (h : Shared c p) (i : T) : Implements c (p i) := by
  obtain ⟨A,B,a,b,ψ,run,out⟩ := h
  obtain ⟨L,R,l,r,v,g⟩ := run.branch i
  refine ⟨L,R,A i,B i,l,r,a i,b i,v,ψ i,g,?_⟩
  rcases out with ⟨d,e⟩|⟨d,e⟩
  · exact .inl ⟨d i,e i⟩
  · exact .inr ⟨d i,e i⟩

/-- The original pure protocol has the mixed protocol's exact acceptance
    probabilities, including on illegal inputs and at cost zero. -/
theorem Shared.purify [Fintype T] (h : Shared c p) (μ : Coins T) :
    Implements c (fun x y => μ.mean (fun i => p i x y)) := by
  obtain ⟨A,B,a,b,ψ,run,out⟩ := h
  obtain ⟨L,R,l,r,v,g⟩ := run.run μ
  refine ⟨L,R,_,_,l,r,_,_,v,_,g,?_⟩
  rcases out with ⟨d,e⟩|⟨d,e⟩
  · refine .inl ⟨fun x j => d j.1 x j.2,fun x y => ?_⟩
    simp_rw [e]
    exact (observe_state μ (fun i => ψ i x y) (fun i => d i x)).symm
  · refine .inr ⟨fun y j => d j.1 y j.2,fun x y => ?_⟩
    simp_rw [e]
    rw [flip]
    exact (observe_state μ (fun i => (ψ i x y)ᵀ) (fun i => d i y)).symm

variable {L R X' Y' : Type} [Fintype L] [Fintype R] {v : Matrix L R ℂ}
    {A B : Type} [Fintype A] [Fintype B] {ψ : X' → Y' → Matrix A B ℂ}

/-- Local coins on the input tapes do not require separate protocols to
    be submitted or a schedule compatibility assumption on a black box. -/
lemma on_tapes (h : Reach X' Y' v c ψ) (x : T → X → X') (y : T → Y → Y') :
    Together X Y T (A:=fun _ => A) (B:=fun _ => B) c
      (fun i s t => ψ (x i s) (y i t)) := by
  induction h with
  | start unit => exact .start (fun _ => v) (fun _ => unit)
  | alice _ U ok ih => exact ih.alice (fun i s => U (x i s)) (fun i s => ok (x i s))
  | bob _ U ok ih => exact ih.bob (fun i t => U (y i t)) (fun i t => ok (y i t))
  | toBob _ ih => exact ih.toBob
  | toAlice _ ih => exact ih.toAlice

lemma local_inputs {q : X' → Y' → ℝ} (h : Implements c q)
    (x : T → X → X') (y : T → Y → Y') : Shared c (fun i s t => q (x i s) (y i t)) := by
  obtain ⟨L,R,A,B,l,r,a,b,v,ψ,g,out⟩ := h
  refine ⟨fun _ => A,fun _ => B,fun _ => a,fun _ => b,_,on_tapes g x y,?_⟩
  rcases out with ⟨d,e⟩|⟨d,e⟩
  · exact .inl ⟨fun i s => d (x i s),fun _ _ _ => e _ _⟩
  · exact .inr ⟨fun i t => d (y i t),fun _ _ _ => e _ _⟩

end PartialComposition.Pattern.Entangled.Coherent
