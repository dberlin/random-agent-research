module

public import PachFirstZero

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open Orthant Real Finset Matrix
namespace Simplex
variable {n : ℕ}

/-- A simultaneous orthogonal transformation of all the inward normals,
written as right multiplication since the normals are rows. -/
def Congruent (S R : Simplex n) := ∃ Q : Matrix (Fin n) (Fin n) ℝ,
  Q*Qᵀ = 1 ∧ Matrix.of S.normals * Q = Matrix.of R.normals

lemma congruent_iff (S R : Simplex n) : S.Congruent R ↔ gram S.normals = gram R.normals := by
  constructor
  · rintro ⟨Q,hQ,he⟩
    have hg : Matrix.of (gram S.normals) = Matrix.of (gram R.normals) := by
      rw [gram_matrix,gram_matrix,← he,transpose_mul,Matrix.mul_assoc,
        ← Matrix.mul_assoc Q,hQ,one_mul]
    exact funext fun i => funext fun j => congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hg
  · intro he
    let A := Matrix.of S.normals
    let B := Matrix.of R.normals
    have hA : IsUnit A := linearIndependent_row_iff_isUnit.mp S.independent
    have h := (isUnit_iff_isUnit_det A).mp hA
    have hg : B*Bᵀ = A*Aᵀ := (gram_matrix R.normals).symm.trans (by rw [← he,gram_matrix])
    refine ⟨A⁻¹*B,?_,mul_nonsing_inv_cancel_left A B h⟩
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc B,hg,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,nonsing_inv_mul _ h,one_mul,← transpose_mul,nonsing_inv_mul _ h,
      transpose_one]

def minimum (S : Simplex 4) := univ.inf' univ_nonempty S.angle

lemma minimum_le (S : Simplex 4) (i : Fin 4) : S.minimum ≤ S.angle i :=
  inf'_le _ (mem_univ i)

lemma le_minimum {S : Simplex 4} {x : ℝ} (hx : ∀ i, x ≤ S.angle i) : x ≤ S.minimum :=
  le_inf' _ _ (fun i _ => hx i)

lemma minimum_eq {S R : Simplex 4} (h : S.Congruent R) : S.minimum = R.minimum := by
  have he : S.angle = R.angle := funext fun i => chance_congr (univ.erase i) ((congruent_iff S R).mp h)
  rw [minimum,minimum,he]

end Simplex
namespace Tetra
variable {r : ℝ}

def model (hr : r ∈ Set.Ioo (-(1:ℝ)/3) 1) : Simplex 4 :=
  ⟨regular r,regular_independent hr,regular_unit (Set.Ioo_subset_Icc_self hr)⟩

lemma model_regular (hr : r ∈ Set.Ioo (-(1:ℝ)/3) 1) : (model hr).Regular r :=
  regular_gram (Set.Ioo_subset_Icc_self hr)

lemma model_angle (hP : Plackett Index) (hr : r ∈ Set.Ioo (-(1:ℝ)/3) 1) (i : Index) :
    4*π*(1/2-(model hr).angle i) = 3*arccos r := by
  have h := Set.Ioo_subset_Icc_self hr
  exact (deletion_perimeter hP (regular_unit h) i).trans (regular_perimeter h i)

lemma model_minimum (hP : Plackett Index) (hr : r ∈ Set.Ioo (-(1:ℝ)/3) 1) (i : Index) :
    (model hr).minimum = (model hr).angle i := by
  refine le_antisymm ((model hr).minimum_le _) (Simplex.le_minimum fun j => ?_)
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [model_angle hP hr i,model_angle hP hr j]

/-- Sharp comparison at each regular volume. Equal or better minimum
forces the same Gram, not just equality of numerical angle bounds. -/
theorem rigidity (hP : Plackett Index) (hr : r ∈ Set.Ioo (-(1:ℝ)/3) 1)
    (S : Simplex 4) (hv : S.volume = (model hr).volume) (h : (model hr).minimum ≤ S.minimum) :
    S.Congruent (model hr) := by
  have ha : S.normals ∈ admissible (arccos r) := by
    refine ⟨S.unit,fun i => ?_⟩
    rw [← deletion_perimeter hP S.unit i,← model_angle hP hr i,← model_minimum hP hr i]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (h.trans (S.minimum_le i)) _)
      (by positivity)
  obtain ⟨v,hm⟩ := minimizer _ ⟨S.normals,ha⟩
  have he := positive_minimum hP hr hm (feasible_positive hP hr hm.1)
  have hm' : Minimizes (arccos r) S.normals :=
    ⟨ha,fun w hw => hv.trans_le (he.symm.trans_le (hm.2 w hw))⟩
  exact (Simplex.congruent_iff _ _).mpr (positive_rigidity hP hr hm' (independent_positive S.independent))

end Tetra
open Tetra

/-- Theorem 14. Every open spherical volume level has a regular
maximizer of the smallest vertex angle, unique up to isometry. -/
theorem theorem14 (hP : Plackett (Fin 4)) {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ r ∈ Set.Ioo (-(1:ℝ)/3) 1, ∃ R : Simplex 4, R.Regular r ∧ R.volume = p ∧
      ∀ S : Simplex 4, S.volume = p → S.minimum ≤ R.minimum ∧
        (S.minimum = R.minimum ↔ S.Congruent R) := by
  obtain ⟨r,hr,he⟩ := regular_at_volume hp hp'
  refine ⟨r,hr,model hr,model_regular hr,he,fun S hS => ?_⟩
  have h := rigidity hP hr S (hS.trans he.symm)
  exact ⟨le_of_not_gt fun hg => hg.ne' (Simplex.minimum_eq (h hg.le)),
    fun h₁ => h h₁.ge,Simplex.minimum_eq⟩

end PachSelection.Spherical
