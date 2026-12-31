module

public import PachSignedSeparation
public import PachShear
public import PachWitnessVolume

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness
open MeasureTheory Matrix Real Finset
open scoped RealInnerProductSpace
variable {d : ℕ}
local notation "ι" => Fin d

def rows (u : ι → V d) : Matrix ι ι ℝ := Matrix.of fun i j => u i j

def build (u : ι → V d) : V d →ₗ[ℝ] V d := (rows u)ᵀ.toEuclideanLin

lemma build_apply (u : ι → V d) (x : V d) : build u x = ∑ i, x i • u i := by
  ext j
  change ((rows u)ᵀ *ᵥ x.ofLp) j = _
  simp only [mulVec,dotProduct,transpose_apply,rows,of_apply,WithLp.ofLp_sum,Finset.sum_apply,
    PiLp.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

lemma build_eval (u : ι → V d) (x : V d) (f : StrongDual ℝ (V d)) :
    f (build u x) = ∑ i, f (u i)*x i := by
  rw [build_apply,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

lemma build_det (u : ι → V d) : LinearMap.det (build u) = (rows u).det := by
  unfold build Matrix.toEuclideanLin
  rw [LinearMap.det_toLpLin,det_transpose]

lemma build_injective (u : ι → V d)
    (hf : ∀ s, ∃ f : StrongDual ℝ (V d), ∀ i, 0 < polarity s i * f (u i)) :
    Function.Injective (build u) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  obtain ⟨j,hj⟩ := not_forall.mp (show ¬∀ j, x j = 0 from fun h => hne (by ext i; exact h i))
  let s (i : ι) := decide (0 ≤ x i)
  obtain ⟨f,hf'⟩ := hf s
  have hs (i : ι) : 0 ≤ f (u i)*x i := by
    have h := hf' i
    by_cases hi : 0 ≤ x i
    · simp [polarity,s,hi] at h
      exact mul_nonneg h.le hi
    · simp [polarity,s,hi] at h
      exact mul_nonneg_of_nonpos_of_nonpos h.le (not_le.mp hi).le
  have hj' : f (u j) ≠ 0 := fun he => (ne_of_gt (hf' j)) (by rw [he,mul_zero])
  have hz := sum_pos' (s := univ) (fun i _ => hs i)
    ⟨j,mem_univ _,lt_of_le_of_ne (hs j) (mul_ne_zero hj' hj).symm⟩
  rw [← build_eval u x f,hx,map_zero] at hz
  exact lt_irrefl _ hz

lemma build_bound (u : ι → V d) (hu : ∀ i, ‖u i‖ ≤ 1) : |LinearMap.det (build u)| ≤ 1 := by
  rw [build_det]
  by_cases he : (rows u).det = 0
  · simp [he]
  have hb := (log_det_row_energy _ he).1
  have ht : (∑ i, ((rows u * (rows u)ᵀ) i i-1)) ≤ 0 := by
    apply sum_nonpos
    intro i _
    rw [sub_nonpos]
    have h := pow_le_pow_left₀ (norm_nonneg _) (hu i) 2
    rw [EuclideanSpace.norm_sq_eq,one_pow] at h
    simp only [Real.norm_eq_abs,sq_abs] at h
    simpa only [Matrix.mul_apply,transpose_apply,rows,of_apply,sq] using h
  exact (log_le_log_iff (abs_pos.mpr he) zero_lt_one).mp (by rw [log_one]; linarith only [hb,ht])

lemma pullback_volume {u : ι → V d} (hin : Function.Injective (build u))
    (hu : ∀ i, ‖u i‖ ≤ 1) (F : Set (V d)) : volume.real F ≤ volume.real (build u ⁻¹' F) := by
  have he : build u '' (build u ⁻¹' F) = F := Set.image_preimage_eq F
    (LinearMap.injective_iff_surjective.mp hin)
  calc
    volume.real F = volume.real (build u '' (build u ⁻¹' F)) := congrArg volume.real he.symm
    _ = |LinearMap.det (build u)| * volume.real (build u ⁻¹' F) := by
      rw [Measure.real,Measure.addHaar_image_linearMap,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _)]
      rfl
    _ ≤ _ := mul_le_of_le_one_left measureReal_nonneg (build_bound u hu)

end PachSelection.OrthantWitness
