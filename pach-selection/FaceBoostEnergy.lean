module

public import FaceBoostDet

@[expose] public section
noncomputable section
namespace PachSelection.GramLift
open Matrix Finset Real
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℝ}

def rowMass (X : Matrix ι ι ℝ) (i : ι) := ∑ j, X i j

def raise (t : ι → ℝ) (J : Finset ι) (u : ℝ) := t + increment J u

omit [Fintype ι] in
lemma raise_ge {t : ι → ℝ} (ht : ∀ i, 1 ≤ t i) (J : Finset ι) {u : ℝ} (hu : 0 ≤ u) (i : ι) :
    1 ≤ raise t J u i := (ht i).trans (le_add_of_nonneg_right (ite_nonneg hu le_rfl))

omit [Fintype ι] in
lemma raise_sq {t : ι → ℝ} {J : Finset ι} (hl : ∀ i ∈ J, t i = 1) (u : ℝ) (i : ι) (hi : i ∈ J) :
    1+(2*u+u^2) = raise t J u i ^ 2 := by
  simp only [raise,Pi.add_apply,increment,ite_eq_left hi,hl i hi]; ring

lemma raise_norm {t : ι → ℝ} {J : Finset ι} (hl : ∀ i ∈ J, t i = 1) (u : ℝ) :
    raise t J u ⬝ᵥ raise t J u = t ⬝ᵥ t + (2*u+u^2)*J.card := by
  have he (i : ι) : raise t J u i*raise t J u i = t i*t i+increment J (2*u+u^2) i := by
    by_cases hi : i ∈ J
    · rw [← sq,← raise_sq hl u i hi,hl i hi,one_mul,increment,ite_eq_left hi]
    simp [raise,increment,hi]
  simp only [dotProduct,he,sum_add_distrib]
  congr 1
  simp [increment,mul_comm]
  exact (mul_add _ _ _).symm

lemma raise_value (h : X.IsHermitian) (hn : ∀ i j, 0 ≤ X i j) {t : ι → ℝ}
    (ht : ∀ i, 1 ≤ t i) (J : Finset ι) {u : ℝ} (hu : 0 ≤ u) :
    t ⬝ᵥ X *ᵥ t + 2*u*(∑ i ∈ J, rowMass X i) ≤ raise t J u ⬝ᵥ X *ᵥ raise t J u := by
  let b := increment J u
  have hb (i : ι) : 0 ≤ b i := ite_nonneg hu le_rfl
  have he : 0 ≤ b ⬝ᵥ X *ᵥ b := sum_nonneg fun i _ => mul_nonneg (hb i)
    (sum_nonneg fun j _ => mul_nonneg (hn i j) (hb j))
  have hc : t ⬝ᵥ X *ᵥ b = b ⬝ᵥ X *ᵥ t := by
    have hh : Xᵀ = X := by rw [← conjTranspose_eq_transpose_of_trivial]; exact h.eq
    have hg := dotProduct_transpose_mulVec X t b
    rw [hh] at hg
    exact hg
  have hm : u*(∑ i ∈ J, rowMass X i) ≤ b ⬝ᵥ X *ᵥ t := by
    have hv (i : ι) : rowMass X i ≤ (X *ᵥ t) i := sum_le_sum fun j _ =>
      le_mul_of_one_le_right (hn i j) (ht j)
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := J) (fun i _ => hv i)) hu).trans_eq ?_
    simp [dotProduct,b,increment,ite_mul,← mul_sum]
  change _ ≤ (t+b) ⬝ᵥ X *ᵥ (t+b)
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,hc]
  linarith only [he,hm]

lemma raise_energy (h : X.IsHermitian) (hn : ∀ i j, 0 ≤ X i j) {t : ι → ℝ}
    (ht : ∀ i, 1 ≤ t i) {J : Finset ι} (hl : ∀ i ∈ J, t i = 1) {u : ℝ} (hu : 0 ≤ u) :
    raise t J u ⬝ᵥ (1-X) *ᵥ raise t J u ≤ t ⬝ᵥ (1-X) *ᵥ t +
      (2*u+u^2)*J.card - 2*u*(∑ i ∈ J, rowMass X i) := by
  simp only [sub_mulVec,one_mulVec,dotProduct_sub,raise_norm hl]
  linarith only [raise_value h hn ht J hu]

end PachSelection.GramLift
