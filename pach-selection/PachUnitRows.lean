module

public import PachClusterExact

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open Finset Real
variable {ι κ : Type} [Fintype κ]

def unitRows (u : ι → κ → ℝ) (i : ι) := (√(gram u i i))⁻¹ • u i

lemma gram_pos {u : ι → κ → ℝ} (hu : LinearIndependent ℝ u) (i : ι) : 0 < gram u i i :=
  lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp (hu.ne_zero i)))

lemma unitRows_independent {u : ι → κ → ℝ} (hu : LinearIndependent ℝ u) :
    LinearIndependent ℝ (unitRows u) :=
  hu.units_smul (fun i => Units.mk0 (√(gram u i i))⁻¹ (inv_pos.mpr (sqrt_pos.mpr (gram_pos hu i))).ne')

lemma unitRows_diag {u : ι → κ → ℝ} (hu : LinearIndependent ℝ u) (i : ι) :
    gram (unitRows u) i i = 1 := by
  have h := gram_pos hu i
  unfold gram at h ⊢
  rw [unitRows,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
    inv_pow,gram,sq_sqrt h.le,inv_mul_cancel₀ h.ne']

lemma unitRows_chance (I : Finset ι) {u : ι → κ → ℝ} (hu : LinearIndependent ℝ u) :
    chance I (unitRows u) = chance I u := by
  unfold chance
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  refine prod_congr rfl fun i _ => ?_
  simp only [unitRows,smul_dotProduct,smul_eq_mul,mul_pos_iff_of_pos_left
    (inv_pos.mpr (sqrt_pos.mpr (gram_pos hu i)))]

/-- Inward normals of a nondegenerate spherical simplex. The coordinates
are ordinary real vectors, with their Euclidean dot product. -/
structure Simplex (n : ℕ) where
  normals : Fin n → Fin n → ℝ
  independent : LinearIndependent ℝ normals
  unit : ∀ i, gram normals i i = 1

namespace Simplex
variable {n : ℕ}

def volume (S : Simplex n) := chance univ S.normals
def angle (S : Simplex n) (i : Fin n) := deletion S.normals i
def geometricMean (S : Simplex n) := (∏ i, S.angle i) ^ (1/(n:ℝ))
def Regular (S : Simplex n) (r : ℝ) : Prop := ∀ i j, gram S.normals i j = if i=j then 1 else r

/-- Vertex angles are exactly the probabilities of the corresponding
orthants with one inequality omitted. -/
theorem angle_eq (S : Simplex n) (i : Fin n) :
    S.angle i = Orthant.probability (univ.erase i) (gram S.normals) :=
  independent_chance _ S.independent

theorem volume_eq (S : Simplex n) : S.volume = Orthant.probability univ (gram S.normals) :=
  independent_chance _ S.independent

theorem realize (m : ℕ) {p q : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (hq : q < p^m*(1/4+p/2)^2) :
    ∃ S : Simplex (m+2), S.volume = p ∧ q < ∏ i, S.angle i := by
  obtain ⟨d,t,_,_,_,hu,he,hgt⟩ := Cluster.exact_volume m hp hp' hq
  let u := Cluster.rows m d t
  refine ⟨⟨unitRows u,unitRows_independent hu,unitRows_diag hu⟩,(unitRows_chance univ hu).trans he,?_⟩
  exact hgt.trans_eq (prod_congr rfl fun i _ => (unitRows_chance (univ.erase i) hu).symm)

end Simplex
end PachSelection.Spherical
