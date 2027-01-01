module

public import PlanarCover
public import PlanarAlternation

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open MeasureTheory Real Set

/-- The two directions are swapped on alternate steps. -/
def first (p : Plane) (a d b : ℝ) (swap : Bool) : Set Plane :=
  if swap then sector p (d+π) (b+π) else sector p a d

lemma menu_row {p x y z : Plane} {a d b : ℝ} (swap : Bool)
    (hx : x ∈ first p a d b swap) (hy : y ∈ first p a d b (!swap))
    (hz : z ∈ sector p b (a+π)) : p ∈ convexHull ℝ ({x,y,z} : Set Plane) := by
  cases swap
  · exact alternating hx hy hz
  · rw [Set.insert_comm]
    exact alternating hy hx hz

def nextStart (α β : ℤ → ℝ) (i : ℤ) (j : Fin 6) := endpoint α β i (j.val+1)-π

def menuLast (p : Plane) (α β : ℤ → ℝ) (i : ℤ) (j : Fin 6) :=
  sector p (endpoint α β i j.val) (endpoint α β i (j.val+1))

lemma menu_cover (p : Plane) (α β : ℤ → ℝ) (period : ∀ i, β (i+3) = β i + 2*π) (i : ℤ)
    (angles : ∀ x : Plane, ∃ u ∈ Ioc (β i) (β i+2*π), ∃ r : ℝ, 0 ≤ r ∧ x = p + r • direction u) :
    ⋃ j, menuLast p α β i j = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨u,hu,r,hr,hx⟩ := angles x
  obtain ⟨j,hj⟩ := mem_iUnion.mp (six_cover α β period i hu)
  exact mem_iUnion.mpr ⟨j,u,hj,r,hr,hx⟩

/-- The same menu works for every third law. The hypotheses on the other
laws are exactly the half-third masses of forward steps. -/
theorem menu_select (p : Plane) (α β : ℤ → ℝ) (period : ∀ i, β (i+3) = β i + 2*π) (i : ℤ)
    (d : Fin 6 → ℝ) (swap : Fin 6 → Bool) (μ ν : Measure Plane)
    (angles : ∀ x : Plane, ∃ u ∈ Ioc (β i) (β i+2*π), ∃ r : ℝ, 0 ≤ r ∧ x = p + r • direction u)
    (mass : ∀ j : Fin 6, endpoint α β i j.val ≤ endpoint α β i (j.val+1) →
      1/6 ≤ μ.real (first p (nextStart α β i j) (d j) (endpoint α β i j.val) (swap j)) ∧
      1/6 ≤ ν.real (first p (nextStart α β i j) (d j) (endpoint α β i j.val) (!(swap j))))
    (τ : Measure Plane) [IsProbabilityMeasure τ] :
    ∃ A B C : Set Plane, 1/6 ≤ μ.real A ∧ 1/6 ≤ ν.real B ∧ 1/6 ≤ τ.real C ∧
      ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, p ∈ convexHull ℝ ({x,y,z} : Set Plane) := by
  have good : ∃ j, 1/6 ≤ τ.real (menuLast p α β i j) := by
    by_contra! bad
    have e := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => bad j)
    have h := measureReal_iUnion_fintype_le (μ:=τ) (menuLast p α β i)
    rw [menu_cover p α β period i angles,probReal_univ] at h
    norm_num at e
    exact e.not_ge h
  obtain ⟨j,hj⟩ := good
  have fwd : endpoint α β i j.val ≤ endpoint α β i (j.val+1) := by
    by_contra! back
    have empty : menuLast p α β i j = ∅ := by simp [menuLast,sector,Icc_eq_empty_of_lt back]
    rw [empty,measureReal_empty] at hj
    norm_num at hj
  obtain ⟨h₁,h₂⟩ := mass j fwd
  refine ⟨_,_,_,h₁,h₂,hj,?_⟩
  intro x hx y hy z hz
  apply menu_row (swap j) hx hy
  simpa only [nextStart,sub_add_cancel] using (show z ∈ sector p (endpoint α β i j.val)
    (endpoint α β i (j.val+1)) from hz)

end PachSelection.OppositeThirds
