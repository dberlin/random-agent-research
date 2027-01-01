module

public import PachGramVolume
public import PachLightShell

/-! Radialization of a translated ball. The cone needed by the fiber
estimate is contained in a segment thickened by the same ball. Discretize
only the segment, not the sphere of directions. -/

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Metric MeasureTheory Module Finset Real
open scoped Pointwise
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def tube (A : E) (R : ℝ) := (fun t : ℝ => t • A) '' Set.Icc (0:ℝ) 1 + closedBall 0 R

lemma tube_compact (A : E) (R : ℝ) : IsCompact (tube A R) :=
  (isCompact_Icc.image (show Continuous (fun t : ℝ => t • A) by fun_prop)).add (isCompact_closedBall _ _)

lemma tube_convex (A : E) (R : ℝ) : Convex ℝ (tube A R) :=
  ((convex_Icc (0:ℝ) 1).linear_image (LinearMap.toSpanSingleton ℝ E A)).add (convex_closedBall _ _)

lemma tube_zero (A : E) {R : ℝ} (hr : 0 ≤ R) : 0 ∈ tube A R :=
  ⟨0,⟨0,⟨le_rfl,zero_le_one⟩,zero_smul _ _⟩,0,mem_closedBall_self hr,zero_add _⟩

lemma tube_mem {A y : E} {R : ℝ} (h : ‖y-A‖ ≤ R) : y ∈ tube A R :=
  ⟨A,⟨1,⟨zero_le_one,le_rfl⟩,one_smul ℝ _⟩,y-A,mem_closedBall_zero_iff.mpr h,add_sub_cancel _ _⟩

lemma mesh {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ j ∈ range (n+1), |t-(j:ℝ)/n| ≤ 1/(n:ℝ) := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  let j := ⌊t*n⌋₊
  have lo : (j:ℝ) ≤ t*n := Nat.floor_le (mul_nonneg ht.1 pos.le)
  have hi : t*n < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have cap : (j:ℝ) ≤ n := lo.trans (mul_le_of_le_one_left pos.le ht.2)
  refine ⟨j,mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast cap)),?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ pos).mpr lo)),le_div_iff₀ pos,sub_mul,
    div_mul_cancel₀ _ pos.ne']
  linarith only [hi]

lemma tube_volume {A : E} (ha : ‖A‖ ≤ 2) {R : ℝ} (hr : 0 ≤ R) {n : ℕ} (hn : 0 < n) :
    volume.real (tube A R) ≤ ((n:ℝ)+1)*(ballKappa d * (R+2/(n:ℝ))^d) := by
  let r := R+2/(n:ℝ)
  let B := fun j : ℕ => closedBall (((j:ℝ)/n) • A) r
  have sub : tube A R ⊆ ⋃ j ∈ range (n+1), B j := by
    rintro _ ⟨_,⟨t,ht,rfl⟩,z,hz,rfl⟩
    obtain ⟨j,hj,near⟩ := mesh hn ht
    refine Set.mem_iUnion₂.mpr ⟨j,hj,?_⟩
    have low : dist (t • A) (((j:ℝ)/n) • A) ≤ 2/(n:ℝ) := by
      rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul near ha (norm_nonneg _) (by positivity)).trans_eq (by ring)
    apply mem_closedBall.mpr
    refine (dist_triangle _ (t • A) _).trans (add_le_add ?_ low)
    simpa using mem_closedBall_zero_iff.mp hz
  have compact : IsCompact (⋃ j ∈ range (n+1), B j) :=
    (range (n+1)).finite_toSet.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  have vol (j : ℕ) : volume.real (B j) = ballKappa d * r^d := by
    have nn : 0 ≤ r := by unfold r; positivity
    unfold B
    rw [Measure.addHaar_real_closedBall' volume _ nn,finrank_euclideanSpace_fin]
    have unit := volume_real_closedBall_eq_kappa E zero_le_one
    rw [finrank_euclideanSpace_fin,one_pow,mul_one] at unit
    rw [unit,mul_comm]
  refine (measureReal_mono sub compact.measure_lt_top.ne).trans ((measureReal_biUnion_finset_le _ B).trans ?_)
  simp [vol,r]

lemma scaled_volume (A : Set E) {s : ℝ} (hs : 0 < s) :
    volume.real (s⁻¹ • A) = volume.real A / s^d := by
  have e := light_scaled_integral (f := fun _ : E => (1:ℝ)) (n := 0)
    (fun _ _ _ => by simp) A (inv_pos.mpr hs)
  simpa only [setIntegral_const,smul_eq_mul,mul_one,one_mul,Nat.add_zero,inv_pow,div_eq_mul_inv,
    mul_comm (volume.real A)] using e

end PachSelection.Refine
