module

public import ObservedRead
public import GuardFamilyResponse

@[expose] public section
noncomputable section
namespace ThresholdCounting.Recover.Observed
open Finset Counted ProductPanel ProjectionGuard ProjectionGuard.GuardPanel Gcost

/-- A common product law and precision, but no common hidden dimension,
rank, error locations, column error allowance, or successful orientation. -/
structure Bank {F : Type} (K : F → Type) (d v : ℕ) where
  s : F → ℕ
  W : ∀ f, Matrix (Fin (s f)) (Fin v) ℚ
  γ : F → ℕ
  θ : ∀ f, Fin (s f) → ℚ
  β : ∀ f, K f → Fin (s f) → ℚ
  τ : ∀ f, K f → ℚ
  μ : Fin v → Bool → ℚ
  ε : ℚ
  pos : 0 < ε

namespace Bank
variable {F : Type} {K : F → Type} {d v : ℕ} (B : Bank K d v)

abbrev Mat (f : F) := Matrix (Fin (B.s f)) (Fin v) ℚ

def gate (f : F) : Input (K f) d v :=
  ⟨B.s f,B.W f,B.γ f,B.θ f,B.β f,B.τ f,B.μ,B.ε,B.pos⟩

variable (L E : ∀ f, B.Mat f)

def Valid := ∀ f, Promise (B.gate f) (L f) (E f)

variable [Fintype F] [∀ f, Fintype (K f)]

def size := univ.sup fun f => (B.gate f).size

/-- Each rank acts only on the charge for its own observed matrix. -/
def recovery (L : ∀ f, B.Mat f) :=
  univ.sup fun f => recoveryCap (L f).rank (inputSize (B.W f) d (B.γ f))

/-- Besides the recovery call, pay for fetching a record and copying the
result into the solver's rational circuit representation. -/
def one (f : F) : Counted (B.Mat f × B.Mat f) := do
  tick (8*Fintype.card F)
  let p ← (B.gate f).setup
  tick (sourceSize p.1 p.2 (B.θ f) (B.β f) (B.τ f) B.μ B.ε)
  pure p

variable [DecidableEq F]

def recover : Counted (∀ f, B.Mat f × B.Mat f) :=
  Families.cfillD (Q:=fun f => B.Mat f × B.Mat f) B.one (fun f => (B.W f,0)) (panelOrder F).items

theorem stored : B.recover.val = fun f => (B.gate f).setup.val := by
  rw [recover,Families.cfillD_val _ _ (panelOrder F)]
  funext f
  simp only [one,bind_val]
  rfl

theorem recover_val (h : B.Valid L E) : B.recover.val = fun f => (L f,E f) := by
  rw [stored]
  exact funext fun f => (h f).setup.1

omit [DecidableEq F] in
theorem source (h : B.Valid L E) (f : F) :
    sourceSize (L f) (E f) (B.θ f) (B.β f) (B.τ f) B.μ B.ε ≤ B.size^11 :=
  (h f).source.trans (Nat.pow_le_pow_left
    (le_sup (f:=fun i => (B.gate i).size) (mem_univ f)) 11)

theorem recover_cost (h : B.Valid L E) :
    let H := Fintype.card F
    B.recover.cost ≤ H * (8*H + (B.recovery L + B.size^11) + 1) := by
  intro H
  unfold recover
  refine (Families.cfillD_cost _ _ _ (c:=8*H+(B.recovery L+B.size^11)) ?_).trans_eq ?_
  · intro f
    simp only [one,bind_cost,tick_cost,(h f).setup.1]
    have paid : (B.gate f).setup.cost ≤ B.recovery L := (h f).setup.2.trans
      (le_sup (f:=fun j => recoveryCap (L j).rank (inputSize (B.W j) d (B.γ j))) (mem_univ f))
    exact Nat.add_le_add le_rfl (Nat.add_le_add paid (B.source L E h f))
  · rw [Order.length]

end Bank
end ThresholdCounting.Recover.Observed
