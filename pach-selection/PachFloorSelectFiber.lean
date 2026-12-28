module

public import PachFloor
public import PachFloorJensen
public import PachFiber

@[expose] public section
noncomputable section
namespace PachSelection
open Finset Real MeasureTheory Metric
open scoped Classical

/-- The proportion in Proposition 2, with `k+1` colors. -/
def alphaStar (k : ℕ) : ℝ :=
  exp (-1/96) * determinantFloor (k+1) /
    (2 * ((k:ℝ)+1) * ballKappa k * (2 * ((k:ℝ)+1)) ^ k)

theorem alphaStar_pos {k : ℕ} (hk : 0 < k) : 0 < alphaStar k := by
  have hG := determinantFloor_pos (Nat.succ_pos k)
  have hκ := ballKappa_pos hk
  unfold alphaStar
  positivity

namespace FiberChart
variable {A ι : Type*} [Fintype A] [Fintype ι]
  (C : FiberChart A (EuclideanSpace ℝ ι))

def starRadius (x : A) := C.height x / (4*((Fintype.card ι:ℝ)+1))

/-- Neighbors use a directed radius in the coordinate sup metric. -/
def starRows (x : A) : Finset A := univ.filter fun y =>
  C.sgn y = C.sgn x ∧ dist (C.w y).ofLp (C.w x).ofLp < 2*C.starRadius x

def starBad (p : A → ℝ) (x : A) : Prop := (∑ y ∈ C.starRows x, p y) < alphaStar (Fintype.card ι)

omit [Fintype A] in
theorem two_starRadius (x : A) : 2*C.starRadius x = C.height x / (2*((Fintype.card ι:ℝ)+1)) := by
  unfold starRadius
  rw [← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity)]
  ring

private theorem star_price {k : ℕ} (hk : 0 < k) {Δ : ℝ} (hΔ : 0 < Δ) :
    Δ^2 * (2 * alphaStar k * (ballKappa k / Δ)) =
      exp (-1/96) / (2*((k:ℝ)+1))^k * (Δ * (determinantFloor (k+1) / ((k:ℝ)+1))) := by
  have hκ := ballKappa_pos hk
  rw [alphaStar]
  field_simp

/-- Strict even if the bad filter is empty. Each cube pays for its own
squared determinant, with no modification of the original index law. -/
theorem star_weight_lt_delta (hk : 0 < Fintype.card ι)
    (hu : ∀ i, ‖C.B (EuclideanSpace.basisFun ι ℝ i)‖ = 1)
    (hd : 0 < |C.B.det|) (p : A → ℝ) (hp : ∀ x, 0 ≤ p x) :
    (∑ x, p x * (if C.starBad p x then (|C.B.det| / C.height x)^2 else 0)) <
      |C.B.det| * (determinantFloor (Fintype.card ι+1) / ((Fintype.card ι:ℝ)+1)) := by
  let k := Fintype.card ι
  let Δ := |C.B.det|
  let L := exp (-1/96) / (2*((k:ℝ)+1))^k
  let S := univ.filter (C.starBad p)
  let g := fun x => ∫ v in ball (C.w x).ofLp (C.starRadius x), floorDensity C.B v
  have ho : (∑ x ∈ S, p x * g x) < 2*alphaStar k * (ballKappa k / Δ) :=
    badCube_floorDensity_lt C.B C.inj (rows := univ) (bad := S) (sgn := C.sgn)
      (w := fun x => (C.w x).ofLp) (r := C.starRadius) (p := p) hk (subset_univ _)
      (fun x _ => hp x) (alphaStar_pos hk) (fun _ hx => (mem_filter.mp hx).2)
  have hl : 0 < L := by unfold L; positivity
  apply lt_of_mul_lt_mul_left _ hl.le
  refine lt_of_le_of_lt ?_ ((mul_lt_mul_of_pos_left ho (pow_pos hd 2)).trans_eq (star_price hk hd))
  simp only [mul_ite,mul_zero,← sum_filter]
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h : L / (C.height x)^2 ≤ g x := by
    unfold L
    rw [div_div]
    exact FloorCube.cube_mass C.B hu (C.w x) rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (hp x)) (sq_nonneg Δ))
  exact le_of_eq (by rw [div_pow]; ring)

theorem star_weight_lt (hk : 0 < Fintype.card ι)
    (hu : ∀ i, ‖C.B (EuclideanSpace.basisFun ι ℝ i)‖ = 1)
    (hd : 0 < |C.B.det| ∧ |C.B.det| ≤ 1) (p : A → ℝ) (hp : ∀ x, 0 ≤ p x) :
    (∑ x, p x * (if C.starBad p x then (|C.B.det| / C.height x)^2 else 0)) <
      determinantFloor (Fintype.card ι+1) / ((Fintype.card ι:ℝ)+1) := by
  have hG := determinantFloor_pos (Nat.succ_pos (Fintype.card ι))
  exact (C.star_weight_lt_delta hk hu hd.1 p hp).trans_le (mul_le_of_le_one_left (by positivity) hd.2)

end FiberChart

#check alphaStar_pos
#check FiberChart.star_weight_lt_delta
#print axioms FiberChart.star_weight_lt_delta
#check FiberChart.star_weight_lt
#print axioms alphaStar_pos
#print axioms FiberChart.star_weight_lt

end PachSelection
