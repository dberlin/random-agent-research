module

public import PromiseEndpointSupport

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Spectral Real
open scoped Classical
variable {I Ω : Type} [Fintype Ω] {B : Bits I Ω} {g : Promise Ω} {r : ℕ}
    {α β : V Ω}

/-- A unit-mass row path with exact opposite endpoints. The band limit is
for every physical polynomial, not just the input coordinates. -/
structure Bridge (B : Bits I Ω) (g : Promise Ω) (time : ℝ) (row : ℝ → V Ω) : Prop where
  positive : 0 < time
  nonneg : ∀ u x, 0 ≤ row u x
  mass : ∀ u, ∑ x, row u x = 1
  legal : ∀ u x, g x = none → row u x = 0
  start : ∀ x, g x ≠ some false → row 0 x = 0
  finish : ∀ x, g x ≠ some true → row time x = 0
  band : ∀ {d : ℕ} {f : V Ω}, Deg B.coord d f → Trig d (fun t => mean (row t) f)

lemma bridge_of_laws (law : Oriented B g r α β) (hr : 0 < r) :
    ∃ time row, Bridge B g time row ∧ time*r ≤ π := by
  obtain ⟨T⟩ := transport law
  obtain ⟨t,ht,stopper,z,nz,hit⟩ := angle_kernel law hr T
  let y := graphMap T (slope r t) z
  let p := z - product (sign g) z
  let q := y - product (sign g) y
  obtain ⟨start,finish⟩ := path_ends T law hr ⟨ht.le,stopper⟩ z y rfl hit
  let M := ∑ x, path T p q 0 x
  have pos : 0 < M := mass_pos T law nz start finish
  let row := fun (u : ℝ) (x : Ω) => path T p q u x * M⁻¹
  have begin_zero (x : Ω) (e : g x ≠ some false) : path T p q 0 x = 0 := by
    rw [start x]
    simp [sign,e]
  have illegal (u : ℝ) (x : Ω) (e : g x = none) : path T p q u x = 0 := by
    rw [path_off T law p q x e u]
    exact begin_zero x (by simp [e])
  refine ⟨2*t,row,⟨by positivity,fun u x => mul_nonneg (path_nonneg T p q u x)
    (inv_nonneg.mpr pos.le),?_,?_,?_,?_,?_⟩,?_⟩
  · intro u
    unfold row
    rw [← sum_mul,constant_mass T law]
    exact mul_inv_cancel₀ pos.ne'
  · intro u x e
    exact mul_eq_zero_of_left (illegal u x e) _
  · intro x e
    exact mul_eq_zero_of_left (begin_zero x e) _
  · intro x e
    apply mul_eq_zero_of_left
    cases gx : g x with
    | none => exact illegal _ x gx
    | some b =>
      cases b
      · rw [finish x]; simp [sign,gx]
      exact (e gx).elim
  · intro d f deg
    convert (path_band T p q law deg).scale M⁻¹ using 1
    funext u
    simp only [mean,row,sum_mul]
    apply sum_congr rfl
    intro x _
    ring
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  have bound := (le_div_iff₀ rp).mp stopper
  linarith only [bound,arctan_lt_pi_div_two (3/2)]

end PartialComposition.Endpoint
