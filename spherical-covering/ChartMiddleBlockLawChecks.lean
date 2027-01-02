module

public import ChartMiddleBlockLawData
public import ChartHighQuotientLocal

@[expose] public section
namespace SphericalCovering.ChartMiddle.Block
open ChartHighQuotient Coupled

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

def models (t : TapeTable) : Bank := fun m j p => (t m j p).model
noncomputable def balls (t : TapeTable) : Table := fun m j p => (t m j p).ball
lemma fits (t : TapeTable) : Coupled.Fits (models t) (balls t) := fun m j p => (t m j p).fits

def offset (k : ℤ) : ℚ := Pilot.center + k/100

def affine (k : ℤ) := Model.affine (rat (offset k)) (rat (1/200))

def translated (k : ℤ) (t : TapeTable) (j : Bool) := [40,42,44,46].all fun m =>
  ChartHighRegular.accepts ((broad m j).model.translate (2*k)) (t m j []).model

/-- Numerical checks only. The map from these tapes to the actual ledger
is independent of the number of pivots and the chosen polynomial degree. -/
structure Verified (k : ℤ) (t : TapeTable) (g : Proposal) : Prop where
  positive : Compute.positive (models t) 46 = true
  recurrence : Compute.accepts 46 (models t) (affine k) = true
  quotients : g.accepts 46 (models t) = true

structure Side (k : ℤ) (t : TapeTable) (g : Proposal) (j : Bool) : Prop where
  shift : translated k t j = true
  pivots : (List.range 6).all (Compute.slice 46 (models t) (affine k) j) = true
  law : g.side 46 (models t) j = true

lemma six {f : ℕ → Bool} (h₀ : f 0 = true) (h₁ : f 1 = true) (h₂ : f 2 = true)
    (h₃ : f 3 = true) (h₄ : f 4 = true) (h₅ : f 5 = true) :
    (List.range 6).all f = true := by
  rw [show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.all_cons,List.all_nil,h₀,h₁,h₂,h₃,h₄,h₅,Bool.and_self]

private lemma both {f : Bool → Bool} (hq : f false = true) (hn : f true = true) :
    [false,true].all f = true := by simp only [List.all_cons,List.all_nil,hq,hn,Bool.and_self]

theorem verified_of_sides {k : ℤ} {t : TapeTable} {g : Proposal}
    (pos : Compute.positive (models t) 46 = true) (side : ∀ j, Side k t g j) :
    Verified k t g :=
  ⟨pos, Compute.assemble (fun j => (side j).pivots),
    both (side false).law (side true).law⟩

theorem pilot_verified : Verified 0 Pilot.table Pilot.proposal := by
  refine ⟨Pilot.positive,?_,Pilot.accepted⟩
  rw [affine,show offset 0 = Pilot.center by simp [offset]]
  exact Pilot.checked

end SphericalCovering.ChartMiddle.Block
