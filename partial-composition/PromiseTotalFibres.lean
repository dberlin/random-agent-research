module

public import PromiseTotalPack

@[expose] public section
noncomputable section
namespace PartialComposition.ParityReset
open Finset
open scoped Classical
open Weighted

variable {I K : Type} {D : ℕ}

/-- The budgets refer to the original sign wires; no dependent parity
wire occurs in this definition. -/
def costs (w : I → ℕ) (f : Promise (Cube I)) : Set ℕ :=
  {d | ∃ p, Budget w bit d p ∧ (∀ x, |p x| ≤ 1) ∧ ∀ x b, f x = some b → 1/3 ≤ sgn b * p x}

def price (w : I → ℕ) (f : Promise (Cube I)) := sInf (costs w f)

lemma copy_budget {u : I → ℕ} {w : K → ℕ} (e : I → K) (same : ∀ i, w (e i) = u i)
    {p : Cube I → ℝ} (h : Budget u bit D p) : Budget w bit D (fun x => p (x ∘ e)) := by
  induction h with
  | const a => exact Budget.const a
  | var i => rw [← same i]; exact Budget.var (e i)
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact h.mul g
  | mono _ a h => exact h.mono a

lemma copy_costs (e : K ≃ I) (w : I → ℕ) (f : Promise (Cube I)) :
    D ∈ costs (w ∘ e) (fun x => f (x ∘ e.symm)) ↔ D ∈ costs w f := by
  constructor
  · rintro ⟨p,b,u,l⟩
    refine ⟨_,copy_budget e (fun _ => rfl) b,fun _ => u _,?_⟩
    intro x a h
    apply l (x ∘ e) a
    change f ((x ∘ e) ∘ e.symm) = some a
    rw [Function.comp_assoc,e.self_comp_symm,Function.comp_id]
    exact h
  rintro ⟨p,b,u,l⟩
  exact ⟨_,copy_budget e.symm (fun i => by simp) b,fun _ => u _,fun x a h => l _ a h⟩

variable [Fintype I]

def fibres (w : I → ℕ) (f : Promise (Cube I)) := packed f (fun i => parity (w i))

lemma fibres_eval (w : I → ℕ) (f : Promise (Cube I)) (x : Cube (Σ i, Fin (w i))) :
    fibres w f x = f (fun i => parityBit (w i) (unpack x i)) :=
  composition_done f (fun i => parity (w i)) (unpack x) _ (fun _ => rfl)

lemma fibres_permute [Fintype K] (e : K ≃ I) (w : I → ℕ) (f : Promise (Cube I)) :
    bdeg (fibres (w ∘ e) (fun x => f (x ∘ e.symm))) = bdeg (fibres w f) := by
  apply permute (Equiv.sigmaCongrLeft (β:=fun i => Fin (w i)) e)
  intro x
  rw [fibres_eval,fibres_eval]
  apply congrArg f
  funext i
  change parityBit (w (e (e.symm i))) (unpack x (e (e.symm i))) = _
  rw [e.apply_symm_apply]

theorem fibres_iff {w : I → ℕ} (p : ∀ i, 0 < w i) (f : Promise (Cube I)) (D : ℕ) :
    bdeg (fibres w f) ≤ D ↔ D ∈ costs w f := by
  let e := (Fintype.equivFin I).symm
  rw [← fibres_permute e,← copy_costs e,fibres,packed_degree]
  exact parity_degree_iff (w ∘ e) (fun i => p (e i)) _ _

theorem price_eq {w : I → ℕ} (p : ∀ i, 0 < w i) (f : Promise (Cube I)) :
    price w f = bdeg (fibres w f) := by
  exact (show IsLeast (costs w f) (bdeg (fibres w f)) from
    ⟨(fibres_iff p f _).mp le_rfl,fun D => (fibres_iff p f D).mpr⟩).csInf_eq

end PartialComposition.ParityReset
