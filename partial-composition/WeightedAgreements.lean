module

public import WeightedOptima
public import WeightedOptimum
public import JointSupport
public import WeightedComposition
import all PackingOptimum

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset FractionalPacking Interpolate ProductLaw
open scoped Classical
variable {I : Type} {u : I → ℕ} {k : ℕ} {n : ℕ}

private lemma character_budget (S : Finset I) : Budget u bit (∑ i ∈ S, u i) (χ S) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact Budget.const 1
  | @insert i S h ih =>
    rw [sum_insert h]
    have e : χ (insert i S) = fun x => bit i x * χ S x := by
      funext x
      simp only [χ,prod_insert h]
    rw [e]
    exact (Budget.var i).mul ih

theorem budget_iff [Fintype I] {q : Cube I → ℝ} :
    Budget u bit k q ↔ HasWeightedDeg (fun i => (u i:ℝ)) k q := by
  constructor
  · intro h S lt
    by_contra nz
    have le := JointProfile.support_cost h (S:=S) (mem_filter.mpr ⟨mem_univ _,nz⟩)
    apply lt.not_ge
    change (∑ i ∈ S, (u i:ℝ)) ≤ (k:ℝ)
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr le
  intro h
  have lift : Budget u bit k (fun x => ∑ S ∈ active q, walshCoeff q S * χ S x) := by
    apply Budget.sum (active q) (fun S x => walshCoeff q S * χ S x)
    intro S hS
    have le : (∑ i ∈ S, (u i:ℝ)) ≤ k := le_of_not_gt fun lt => (mem_filter.mp hS).2 (h S lt)
    exact ((character_budget (u:=u) S).mono (by exact_mod_cast le)).smul _
  exact (funext (FractionalPacking.expand q)).symm ▸ lift

/-- At unit thresholds testing all known signs is exactly vertex testing. -/
theorem unit_costs (w : Fin n → ℝ) (f : Promise (Cube (Fin n))) :
    weakCosts w (fun _ => 1) f = boxDegrees w f := by
  ext d
  constructor
  · rintro ⟨P,c,b,h⟩
    refine ⟨P,c,b,fun x a hx => h _ (fun i => ?_) x a hx (fun i => ?_)⟩
    · simp [vertex,bit,abs_sgn]
    · rw [vertex,bit,← pow_two,sgn_sq]
  rintro ⟨P,c,b,h⟩
  refine ⟨P,c,b,fun t ht x a hx known => ?_⟩
  have eq : t = vertex x := by
    funext i
    have bound := abs_le.mp (ht i)
    have g := known i
    change 1 ≤ sgn (x i) * t i at g
    change t i = sgn (x i)
    cases hi : x i <;> rw [hi] at g <;> unfold sgn at g ⊢ <;> norm_num at g ⊢ <;> linarith
  rw [eq]
  exact h x a hx

/-- The two weighted degree interfaces agree, including zero tariffs
    and the empty outer promise. -/
theorem outer_iff (w : Fin n → ℕ) (f : Promise (Cube (Fin n))) :
    k ∈ outerApprox w f ↔ (k:ℝ) ∈ weakCosts (fun i => (w i:ℝ)) (fun _ => 1) f := by
  rw [unit_costs,box_iff (fun i => Nat.cast_nonneg _),and_iff_right (Nat.cast_nonneg _)]
  constructor
  · rintro ⟨p,h,b,test⟩
    exact ⟨p,budget_iff.mp h,b,test⟩
  rintro ⟨p,h,b,test⟩
  exact ⟨p,budget_iff.mpr h,b,test⟩

theorem same_integer_minimum {w : Fin n → ℕ} {f : Promise (Cube (Fin n))}
    (h : IsLeast (outerApprox w f) k) :
    IsLeast (weakCosts (fun i => (w i:ℝ)) (fun _ => 1) f) (k:ℝ) := by
  refine ⟨(outer_iff w f).mp h.1,?_⟩
  intro d hd
  rw [unit_costs,box_iff (fun i => Nat.cast_nonneg _)] at hd
  obtain ⟨nn,p,deg,b,test⟩ := hd
  have floor : ⌊d⌋₊ ∈ outerApprox w f := by
    refine ⟨p,budget_iff.mpr ?_,b,test⟩
    intro S lt
    apply deg
    by_contra! le
    have a : (↑(∑ i ∈ S, w i) : ℝ) ≤ d := by simpa only [Nat.cast_sum] using le
    apply lt.not_ge
    change (∑ i ∈ S, (w i:ℝ)) ≤ (⌊d⌋₊:ℝ)
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (Nat.le_floor a)
  exact (Nat.cast_le.mpr (h.2 floor)).trans (Nat.floor_le nn)

end PartialComposition.Weighted
