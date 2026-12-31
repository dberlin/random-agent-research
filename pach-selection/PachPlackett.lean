module

public import PachOrthantCondition

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

open Finset Real

variable {ι : Type} [DecidableEq ι]

/-- Normalized contribution per ordered edge, with the common `1/π` removed.
On the diagonal its value is immaterial because the diagonal is fixed. -/
def factor (I : Finset ι) (A : ArrayOn ι) (i j : ι) : ℝ :=
  if i = j then 1 else ratio (rest I i j) (conditional A i j) / √(pairDet A i j)

def edgeSum (I : Finset ι) (A B C : ArrayOn ι) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I, (B i j - A i j) * factor I C i j

/-- External input: Plackett's reduction formula for the multivariate normal
integral (Biometrika 41 (1954), 351–360, doi:10.1093/biomet/41.3-4.351),
in fixed-diagonal path form. The joint zero density is `1/(2π√det)` and
the other variables have the Schur-complement covariance. Normalizing by
`2^|I|` contributes a factor four, while counting ordered edges contributes
a factor one half. This premise involves only positive definite covariances. -/
def Plackett (ι : Type) [DecidableEq ι] : Prop :=
  ∀ (I : Finset ι) (A B : ArrayOn ι), Positive I A → Positive I B →
    (∀ i ∈ I, A i i = B i i) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivAt (fun u => ratio I (segment A B u)) (edgeSum I A B (segment A B t) / π) t

variable {I : Finset ι} {A B : ArrayOn ι}

lemma factor_nonneg (I : Finset ι) (A : ArrayOn ι) (i j : ι) : 0 ≤ factor I A i j := by
  unfold factor
  exact ite_nonneg zero_le_one (div_nonneg (ratio_nonneg _ _) (sqrt_nonneg _))

omit [DecidableEq ι] in
lemma segment_symm (ha : ∀ i ∈ I, ∀ j ∈ I, A i j = A j i)
    (hb : ∀ i ∈ I, ∀ j ∈ I, B i j = B j i) (t : ℝ) :
    ∀ i ∈ I, ∀ j ∈ I, segment A B t i j = segment A B t j i := by
  intro i hi j hj
  rw [segment, segment, ha i hi j hj, hb i hi j hj]

lemma plackett_mvt (hP : Plackett ι) (ha : Positive I A) (hb : Positive I B)
    (hd : ∀ i ∈ I, A i i = B i i) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, π * (ratio I B - ratio I A) = edgeSum I A B (segment A B t) := by
  have h := hP I A B ha hb hd
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun u => ratio I (segment A B u))
    (fun u => edgeSum I A B (segment A B u) / π) zero_lt_one
    (fun u hu => (h u hu).continuousAt.continuousWithinAt)
    (fun u hu => h u (Set.Ioo_subset_Icc_self hu))
  have h₀ : segment A B 0 = A := by funext i j; simp [segment]
  have h₁ : segment A B 1 = B := by funext i j; simp [segment]
  rw [h₀, h₁, sub_zero, div_one, div_eq_iff pi_pos.ne'] at he
  exact ⟨t, ht, (mul_comm _ _).trans he.symm⟩

lemma probability_mono (hP : Plackett ι) (ha : Positive I A) (hb : Positive I B)
    (hd : ∀ i ∈ I, A i i = B i i) (hle : ∀ i ∈ I, ∀ j ∈ I, A i j ≤ B i j) :
    probability I A ≤ probability I B := by
  obtain ⟨t, _, he⟩ := plackett_mvt hP ha hb hd
  have hh : 0 ≤ edgeSum I A B (segment A B t) := sum_nonneg fun i hi =>
    sum_nonneg fun j hj => mul_nonneg (sub_nonneg.mpr (hle i hi j hj)) (factor_nonneg _ _ _ _)
  rw [← he] at hh
  exact le_of_mul_le_mul_left (sub_nonneg.mp (nonneg_of_mul_nonneg_right hh pi_pos))
    (by positivity : 0 < (2 : ℝ)^I.card)

end PachSelection.Orthant
