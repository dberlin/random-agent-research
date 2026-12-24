module
public import WeightedBits
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
open scoped InnerProductSpace
variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rectangleVector (v : Fin N → ℝ) (m : ℕ) (side : Bool) (F : ℕ → E)
    (x : Cube (Fin N)) (i : Fin N) : E :=
  bitFactor v m side x i • F (sites x).card

private theorem sum_bits (x : Cube (Fin N)) :
    (∑ i, if x i then (1 : ℝ) else 0) = (sites x).card := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; rfl

theorem rectangleVector_inner (v : Fin N → ℝ) (m : ℕ) (F G : ℕ → E)
    (x y : Cube (Fin N)) (hv : ∀ i, 0 ≤ v i)
    (hx : (sites x).card ≤ 2*m) (hy : (sites y).card ≤ 2*m)
    (hne : (sites x).card ≠ (sites y).card)
    (hFG : ⟪F (sites x).card, G (sites y).card⟫_ℝ =
      1 / ((sites y).card - ((sites x).card : ℝ))) :
    ∑ i ∈ univ.filter (fun i => x i ≠ y i),
      ⟪rectangleVector v m false F x i, rectangleVector v m true G y i⟫_ℝ = 1 := by
  rw [sum_filter]
  have hd : (sites y).card - ((sites x).card : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  suffices h : ∀ i, (if x i ≠ y i then
      ⟪rectangleVector v m false F x i, rectangleVector v m true G y i⟫_ℝ else 0) =
      ((if y i then (1 : ℝ) else 0) - (if x i then 1 else 0)) *
        ⟪F (sites x).card, G (sites y).card⟫_ℝ by
    simp_rw [h]
    rw [← sum_mul, sum_sub_distrib, sum_bits, sum_bits, hFG, mul_div_cancel₀ _ hd]
  intro i
  by_cases h : x i ≠ y i
  · rw [ite_eq_left h, rectangleVector, rectangleVector, real_inner_smul_left,
      real_inner_smul_right, ← mul_assoc, bitFactor_mul_of_counts v m x y i hv hx hy h]
  · simp [not_ne_iff.mp h]

theorem rectangleVector_cost (v : Fin N → ℝ) (m : ℕ) (side : Bool) (F : ℕ → E)
    (x : Cube (Fin N)) (B : ℝ) (hv : ∀ i, 0 ≤ v i) (hx : (sites x).card ≤ 2*m)
    (hF : ‖F (sites x).card‖ ^ 2 ≤ B) :
    ∑ i, v i * ‖rectangleVector v m side F x i‖ ^ 2 ≤ 3 * B * gauge v m := by
  have h := bitFactor_cost v m side x hv hx
  have hn : 0 ≤ 3 * gauge v m :=
    (sum_nonneg fun i _ => mul_nonneg (hv i) (sq_nonneg _)).trans h
  simp only [rectangleVector, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc]
  rw [← sum_mul, mul_right_comm 3 B]
  exact mul_le_mul h hF (sq_nonneg _) hn

section Slots
variable {R : Type*} [Fintype R] {H : R → Type*}
  [∀ r, NormedAddCommGroup (H r)] [∀ r, InnerProductSpace ℝ (H r)]

open Classical in
def rectangleSlots (A : R → Set (Cube (Fin N)))
    (U : ∀ r, Cube (Fin N) → Fin N → H r) (x : Cube (Fin N)) (i : Fin N) :
    PiLp 2 H := WithLp.toLp 2 fun r => if x ∈ A r then U r x i else 0

/-- Every covered pair has exactly one shared slot. -/
theorem rectangleSlots_inner (A C : R → Set (Cube (Fin N)))
    (U V : ∀ r, Cube (Fin N) → Fin N → H r) (x y : Cube (Fin N))
    (hcover : ∃! r, x ∈ A r ∧ y ∈ C r)
    (hlocal : ∀ r, x ∈ A r → y ∈ C r →
      ∑ i ∈ univ.filter (fun i => x i ≠ y i), ⟪U r x i, V r y i⟫_ℝ = 1) :
    ∑ i ∈ univ.filter (fun i => x i ≠ y i),
      ⟪rectangleSlots A U x i, rectangleSlots C V y i⟫_ℝ = 1 := by
  classical
  obtain ⟨r, ⟨hx, hy⟩, hu⟩ := hcover
  rw [← hlocal r hx hy]
  refine sum_congr rfl fun i _ => ?_
  rw [PiLp.inner_apply, sum_eq_single r]
  · simp [rectangleSlots, hx, hy]
  · intro s _ hs
    by_cases h : x ∈ A s
    · have hn : y ∉ C s := fun k => hs (hu s ⟨h,k⟩)
      simp [rectangleSlots, hn]
    · simp [rectangleSlots, h]
  · simp

open Classical in
theorem rectangleSlots_cost (v : Fin N → ℝ) (A : R → Set (Cube (Fin N)))
    (U : ∀ r, Cube (Fin N) → Fin N → H r) (x : Cube (Fin N)) (W : R → ℝ)
    (hlocal : ∀ r, x ∈ A r → ∑ i, v i * ‖U r x i‖ ^ 2 ≤ W r) :
    ∑ i, v i * ‖rectangleSlots A U x i‖ ^ 2 ≤ ∑ r ∈ univ.filter (fun r => x ∈ A r), W r := by
  simp_rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, mul_sum]
  rw [sum_comm, sum_filter]
  refine sum_le_sum fun r _ => ?_
  by_cases h : x ∈ A r
  · simpa [rectangleSlots, h, real_inner_self_eq_norm_sq] using hlocal r h
  · simp [rectangleSlots, h]
end Slots

#check rectangleVector_inner
#print axioms rectangleVector_inner
#check rectangleVector_cost
#print axioms rectangleVector_cost
#check rectangleSlots_inner
#print axioms rectangleSlots_inner
#check rectangleSlots_cost
#print axioms rectangleSlots_cost
end PartialComposition.Weighted
