module

public import CoherentMixture
public import PrivateMessages

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Entangled.Coherent
open Private Finset
variable {X Y A B T : Type} [Fintype A] [Fintype B] [Fintype T] {c : ℕ}

/-- Each player sees its own tape as part of its local input for the
    entire computation. No gates are charged for classical decisions. -/
theorem independent {q : X × A → Y × B → ℝ} (h : Implements c q) (μ : Coins A) (ν : Coins B) :
    Implements c (fun x y => μ.mean fun a => ν.mean fun b => q (x,a) (y,b)) := by
  have first := (local_inputs h (fun _ : B => id) (fun b y => (y,b))).purify ν
  exact (local_inputs first (fun a x => (x,a)) (fun _ : A => id)).purify μ

private lemma commute (μ : Coins A) (ν : Coins B) (p : A → B → ℝ) :
    μ.mean (fun i => ν.mean (p i)) = ν.mean (fun j => μ.mean (fun i => p i j)) := by
  simp only [Coins.mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

/-- Shared classical randomness, plus independent private tapes. Only
    the average is taken; there is no correctness condition per seed. -/
theorem purify (σ : Coins T) (μ : Coins A) (ν : Coins B)
    {p : T → X × A → Y × B → ℝ} (h : Shared c p) :
    Implements c (fun x y => σ.mean fun t => μ.mean fun a => ν.mean fun b => p t (x,a) (y,b)) := by
  have e (x : X) (y : Y) :
      σ.mean (fun t => μ.mean fun a => ν.mean fun b => p t (x,a) (y,b)) =
      μ.mean (fun a => ν.mean fun b => σ.mean fun t => p t (x,a) (y,b)) := by
    rw [commute σ μ (fun t a => ν.mean fun b => p t (x,a) (y,b))]
    exact congrArg μ.mean (funext fun a => commute σ ν (fun t b => p t (x,a) (y,b)))
  simp_rw [e]
  exact independent (h.purify σ) μ ν

/-- The seed can select arbitrary prior pure entanglement and local
    operators, but not the communication directions or designated party. -/
def Mixed (c : ℕ) (q : X → Y → ℝ) : Prop :=
  ∃ (T A B : Type) (_ : Fintype T) (_ : Fintype A) (_ : Fintype B)
    (σ : Coins T) (μ : Coins A) (ν : Coins B) (p : T → X × A → Y × B → ℝ),
    Shared c p ∧ ∀ x y, q x y = σ.mean fun t => μ.mean fun a => ν.mean fun b => p t (x,a) (y,b)

/-- Equality of the full sets of attainable probability matrices at
    each qubit cost. In particular both upper and lower bounds transfer. -/
theorem mixed_iff {q : X → Y → ℝ} : Mixed c q ↔ Implements c q := by
  constructor
  · rintro ⟨T,A,B,t,a,b,σ,μ,ν,p,h,e⟩
    rw [show q = _ from funext fun x => funext (e x)]
    exact purify σ μ ν h
  intro h
  refine ⟨Unit,Unit,Unit,_,_,_,certain,certain,certain,
    fun _ x y => q x.1 y.1,local_inputs h (fun _ => Prod.fst) (fun _ => Prod.fst),?_⟩
  intro x y
  simp [Coins.mean,certain]

end PartialComposition.Pattern.Entangled.Coherent
