module

public import PachRefineSlice
public import PachRefineEnergy
public import PachRefineTail

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open MeasureTheory Finset Metric WithLp Module Matrix Real
variable {d : ℕ} {a c : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Matrix (Fin d) (Fin d) ℝ

def component (D : M) (i j : Fin d) : ShiftSpace i →ₗ[ℝ] ℝ :=
  { toFun := fun z => lightRows D i z j
    map_add' := by intros; rw [map_add]; rfl
    map_smul' := by intros; rw [map_smul]; rfl }

def projCost (D : M) (i j : Fin d) := ∑ l : {l // l ≠ i}, (D l j)^2

def projRadius (D : M) (i : Fin d) (c : ℝ) (j : Fin d) := √(8*c^2*(1+projCost D i j))

lemma component_eq (D : M) (i j : Fin d) (z : ShiftSpace i) :
    component D i j z = ∑ l : {l // l ≠ i}, D l j*z l := by
  change lightRows D i z j = _
  rw [lightRows_apply]
  let proj : E →ₗ[ℝ] ℝ := { toFun := fun y => y j, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  change proj (∑ l : {l // l ≠ i}, z l • toLp 2 (D l)) = _
  rw [map_sum]
  exact sum_congr rfl fun l _ => mul_comm _ _

lemma projCost_nn (D : M) (i j : Fin d) : 0 ≤ projCost D i j := sum_nonneg fun _ _ => sq_nonneg _

lemma projRadius_pos (D : M) (i : Fin d) (cp : 0 < c) (j : Fin d) : 0 < projRadius D i c j := by
  have h := projCost_nn D i j
  unfold projRadius
  positivity

lemma projRadius_eq (D : M) (i : Fin d) (c : ℝ) (j : Fin d) :
    (projRadius D i c j)^2 = 8*c^2*(1+projCost D i j) := by
  have h := projCost_nn D i j
  exact sq_sqrt (by positivity)

lemma component_bound (D : M) (i j : Fin d) (ha : 0 ≤ a) (hac : a ≤ c) :
    4*(∫ z in domain i a c, (component D i j z)^2) ≤
      (projRadius D i c j)^2*volume.real (domain i a c) := by
  have h := projected_second ha hac (fun l : {l // l ≠ i} => D l j)
  simp only [component_eq,projRadius_eq,domain,projCost]
  linarith only [h,mul_nonneg (sq_nonneg c) (measureReal_nonneg (μ:=volume) (s:=slice {l // l ≠ i} a c))]

lemma total_cost (D : M) (i : Fin d) :
    ∑ j, projCost D i j ≤ ∑ l, ‖toLp 2 (D l)‖^2 := by
  unfold projCost
  rw [sum_comm,Fintype.sum_eq_add_sum_subtype_ne (fun l => ‖toLp 2 (D l)‖^2) i]
  apply le_add_of_nonneg_of_le (sq_nonneg _)
  refine sum_le_sum fun l _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]

def budget (n d : ℕ) (c P : ℝ) := (2*n:ℝ)^2*(8*c^2*((d:ℝ)+P))

lemma physical_norm (D : M) {i : Fin d} {P : ℝ} (n : ℕ) (hp : ∑ l, ‖toLp 2 (D l)‖^2 ≤ P)
    {z : ShiftSpace i} (hz : z ∈ simultaneous n (component D i) (projRadius D i c)) :
    ‖lightRows D i z‖^2 ≤ budget n d c P := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ j, ((2*n:ℝ)*projRadius D i c j)^2 := by
      refine sum_le_sum fun j _ => ?_
      exact sq_le_sq.mpr ((hz j).trans (le_abs_self _))
    _ = budget n d c (∑ j, projCost D i j) := by
      simp only [mul_pow (2*n:ℝ),projRadius_eq,← mul_sum,sum_add_distrib,sum_const,
        card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,budget]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((total_cost D i).trans hp)) (by positivity)) (sq_nonneg _)

lemma physical_good (D : M) (i : Fin d) {P : ℝ} (n : ℕ) (hd : 0 < finrank ℝ (ShiftSpace i))
    (ha : 0 < a) (hac : a ≤ c) (hp : ∑ l, ‖toLp 2 (D l)‖^2 ≤ P) :
    2^n*volume.real (domain i a c \ {z | ‖lightRows D i z‖^2 ≤ budget n d c P}) ≤
      (d:ℝ)*(2*volume.real (domain i a c)) := by
  have h := simultaneous_volume hd (Q:=domain i a c) slice_compact slice_convex
    (component D i) (projRadius D i c) (projRadius_pos D i (ha.trans_le hac))
    (fun j => component_bound D i j ha.le hac) n
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ ?_) (by positivity)) h
  · exact fun _ hz => ⟨hz.1,fun h' => hz.2 (physical_norm D n hp h')⟩
  · exact ((measure_mono Set.sdiff_subset).trans_lt (show IsCompact (domain i a c) from slice_compact).measure_lt_top).ne

end PachSelection.Refine
