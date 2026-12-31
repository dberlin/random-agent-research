module

public import SurfaceGaussian
public import PachGramExtension
public import PachUnitRows

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open MeasureTheory Finset Orthant
open OrthantWitness (Sphere sphericalMass)
open scoped Classical
variable {d : ℕ} {ι κ ν : Type} [Fintype κ] [Fintype ν]

def region (I : Finset ι) (u : ι → Fin d → ℝ) : Set (Sphere d) :=
  {v | ∀ i ∈ I, 0 < u i ⬝ᵥ v.val.ofLp}

lemma row_mass (hd : 0 < d) (I : Finset ι) (u : ι → Fin d → ℝ) :
    chance I u = sphericalMass (region I u) := by
  let S := cut (fun i => -u i) I
  have test (x : Fin d → ℝ) : x ∈ S ↔ ∀ i ∈ I, 0 < u i ⬝ᵥ x := by
    simp only [S,cut,Set.mem_ofPred_eq,neg_dotProduct,neg_lt_zero]
  have eq : LiftBound.unitTrace ((WithLp.ofLp : ApexSection.V d → _) ⁻¹' S) = region I u := by
    ext v; exact test v.val.ofLp
  have m : MeasurableSet S := (cut_open _ _).measurableSet
  rw [← eq,← gaussian_surface hd m (cut_radial _ _),← integral_indicator_one m,chance]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx,Pi.one_apply]
    exact prod_eq_one fun i hi => ite_eq_left ((test x).mp hx i hi)
  · rw [Set.indicator_of_notMem hx]
    obtain ⟨i,h⟩ := not_forall.mp (mt (test x).mpr hx)
    obtain ⟨hi,le⟩ := not_imp.mp h
    exact prod_eq_zero hi (ite_eq_right le)

private def keep (I : Finset ι) (u : ι → κ → ℝ) (i : ι) :=
  if i ∈ I then u i else 0

private lemma kept (I : Finset ι) (u : ι → κ → ℝ) : chance I (keep I u) = chance I u := by
  apply integral_congr_ae
  filter_upwards with x
  exact prod_congr rfl fun i hi => by rw [keep,ite_eq_left hi]

lemma chance_active (I : Finset ι) {u : ι → κ → ℝ} {v : ι → ν → ℝ}
    (h : ∀ i ∈ I, ∀ j ∈ I, u i ⬝ᵥ u j = v i ⬝ᵥ v j) : chance I u = chance I v := by
  rw [← kept I u,← kept I v]
  apply chance_congr
  funext i j
  by_cases hi : i ∈ I
  · by_cases hj : j ∈ I
    · simp only [gram,keep,ite_eq_left hi,ite_eq_left hj,h i hi j hj]
    · simp [gram,keep,hj]
  · simp [gram,keep,hi]

theorem Simplex.volume_surface (S : Simplex d) (hd : 0 < d) :
    S.volume = sphericalMass (region univ S.normals) := row_mass hd _ _

end PachSelection.Spherical
