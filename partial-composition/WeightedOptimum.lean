module
public import WeightedConverse
public import WeightedGrid
public import WeightedTight
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset

variable {n : ℕ} {μ γ : Fin n → ℝ} {f : Promise (Cube (Fin n))}

def weakCosts (μ γ : Fin n → ℝ) (f : Promise (Cube (Fin n))) : Set ℝ :=
  {B | ∃ P, Cost μ B P ∧ Known f γ P}

def certifiedCosts (μ γ : Fin n → ℝ) (f : Promise (Cube (Fin n))) : Set ℝ :=
  {B | ∃ P, Certified μ B P ∧ Robust f γ P}

/-- The cost with only fully known tests at margin 1/3 and the cost with
both certificates and every forced test at margin 3/5 attain their minima.
The same layer expression bounds both, including when no labels oppose. -/
theorem weighted_margins (layer : Layered f) (hμ : ∀ i, 0 < μ i)
    (hg : ∀ i, 0 < γ i) (one : ∀ i, γ i ≤ 1) (ord : Antitone (fun i => μ i / γ i)) :
    let B := realFormula f (fun i => μ i / γ i)
    ∃ d e, IsLeast (weakCosts μ γ f) d ∧ IsLeast (certifiedCosts μ γ f) e ∧
      B ≤ 8 * lowerPrice^2 * d ∧ d ≤ e ∧ e ≤ 38600 * (307200 * B) := by
  intro B
  have incl : certifiedCosts μ γ f ⊆ weakCosts μ γ f := by
    rintro b ⟨P,hp,h⟩
    exact ⟨P,hp.1,h.known⟩
  have upp : 38600 * (307200 * B) ∈ certifiedCosts μ γ f :=
    (real_witness layer (fun i => div_pos (hμ i) (hg i)) ord).margins hμ hg
      (mul_nonneg (by norm_num) (realFormula_nn _ _))
  obtain ⟨d,hd⟩ := grid_min hμ (weakCosts μ γ f) ⟨_,incl upp⟩ (by
    rintro b ⟨P,hp,h⟩
    obtain ⟨a,ha,le⟩ := hp.tight
    exact ⟨a,⟨P,ha,h⟩,le⟩)
  obtain ⟨e,he⟩ := grid_min hμ (certifiedCosts μ γ f) ⟨_,upp⟩ (by
    rintro b ⟨P,hp,h⟩
    obtain ⟨a,ha,le⟩ := hp.tight
    exact ⟨a,⟨P,ha,h⟩,le⟩)
  obtain ⟨P,hp,h⟩ := hd.1
  exact ⟨d,e,hd,he,h.lower hp hμ hg one ord,hd.2 (incl he.1),he.2 upp⟩

/-- Any accuracy condition between these two, without certificates, also
has an attained optimum. In particular the margin can stay at 3/5 when
testing only fully known signs, or at 1/3 when testing all forced signs. -/
theorem intermediate_margins (layer : Layered f) (hμ : ∀ i, 0 < μ i)
    (hg : ∀ i, 0 < γ i) (one : ∀ i, γ i ≤ 1) (ord : Antitone (fun i => μ i / γ i))
    (test : ((Fin n → ℝ) → ℝ) → Prop)
    (weak : ∀ P, test P → Known f γ P) (strong : ∀ P, Robust f γ P → test P) :
    let B := realFormula f (fun i => μ i / γ i)
    ∃ D, IsLeast {b | ∃ P, Cost μ b P ∧ test P} D ∧
      B ≤ 8 * lowerPrice^2 * D ∧ D ≤ 38600 * (307200 * B) := by
  intro B
  obtain ⟨_,e,_,he,_,_,upper⟩ := weighted_margins layer hμ hg one ord
  let S : Set ℝ := {b | ∃ P, Cost μ b P ∧ test P}
  have se : e ∈ S := by
    obtain ⟨P,hp,h⟩ := he.1
    exact ⟨P,hp.1,strong P h⟩
  obtain ⟨D,hD⟩ := grid_min hμ S ⟨e,se⟩ (by
    rintro b ⟨P,hp,h⟩
    obtain ⟨a,ha,le⟩ := hp.tight
    exact ⟨a,⟨P,ha,h⟩,le⟩)
  obtain ⟨P,hp,h⟩ := hD.1
  exact ⟨D,hD,(weak P h).lower hp hμ hg one ord,(hD.2 se).trans upper⟩

#check intermediate_margins
#print axioms intermediate_margins
#check weighted_margins
#print axioms weighted_margins
end PartialComposition.Weighted
