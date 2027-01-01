module

public import PlackettSimplex

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Orthant
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

/-- The zero-diagonal signed matrix, not the negative Gram at collisions. -/
def signedEntry (i j : ι) := if i = j then (0:ℝ) else F.x i j

lemma signed_symm (i j : ι) : F.signedEntry i j = F.signedEntry j i := by
  simp only [signedEntry,F.symm i j,eq_comm (a := i) (b := j)]

/-- Rayleigh bound on all principal submatrices of order at most `q`. -/
def Restricted (q : ℕ) (c : ℝ) (X : ArrayOn ι) :=
  ∀ I : Finset ι, I.card ≤ q → ∀ v : ι → ℝ,
    |∑ i ∈ I, ∑ j ∈ I, v i * X i j * v j| ≤ c * ∑ i ∈ I, v i ^ 2

/-- First signed regime of Theorem 13′. -/
def LowerRestricted (q : ℕ) (c : ℝ) :=
  ∀ I : Finset ι, I.card ≤ q → ∀ v : ι → ℝ,
    -c * (∑ i ∈ I, v i ^ 2) ≤ ∑ i ∈ I, ∑ j ∈ I, v i * F.signedEntry i j * v j

/-- Second signed regime of Theorem 13′. -/
def NegativeRestricted (q : ℕ) (c : ℝ) :=
  Restricted (n := n) q c (fun i j => max 0 (-F.signedEntry i j)) ∧
  ∀ I : Finset ι, I.card ≤ q → ∀ i ∈ I, (∑ j ∈ I, F.signedEntry i j ^ 2) ≤ c^2

/-- The explicit restricted-norm regime, including the option to use the
area bound instead of testing entrywise nonnegative blocks. -/
def GramRestricted (q : ℕ) :=
  Restricted q 0.0001 F.signedEntry ∧
  ((∀ i, (q:ℝ) * F.w i ≤ 0.001) ∨
    ∀ I : Finset ι, I.card ≤ q → (∀ i ∈ I, ∀ j ∈ I, 0 ≤ F.signedEntry i j) →
      (∑ i ∈ I, ∑ j ∈ I, F.signedEntry i j) ≤ 0.00000001 * I.card)

lemma gram_of_restricted {q : ℕ} (h : Restricted q 0.00000001 F.signedEntry) :
    F.GramRestricted q := by
  constructor
  · intro I hc v
    exact (h I hc v).trans (mul_le_mul_of_nonneg_right (by norm_num)
      (sum_nonneg fun _ _ => sq_nonneg _))
  · right
    intro I hc _
    simpa using (le_abs_self _).trans (h I hc (fun _ => 1))

lemma signed_upper {I : Finset ι} (hp : Positive I F.covariance) (v : ι → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, v i * F.signedEntry i j * v j) ≤ ∑ i ∈ I, v i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, v i * F.covariance i j * v j := by
    by_cases hn : ∃ i ∈ I, v i ≠ 0
    · exact (hp.2 v hn).le
    · push Not at hn
      exact sum_nonneg fun i hi => sum_nonneg fun j _ => by simp [hn i hi]
  have he (i j : ι) : v i * F.covariance i j * v j =
      (if i = j then v i ^ 2 else 0) - v i * F.signedEntry i j * v j := by
    by_cases hij : i = j <;> simp [covariance,signedEntry,hij,sq]
  simp only [he,sum_sub_distrib] at h
  have hl : (∑ i ∈ I, ∑ j ∈ I, if i = j then v i ^ 2 else 0) = ∑ i ∈ I, v i ^ 2 := by
    exact sum_congr rfl fun i hi => by simp [hi]
  rw [hl] at h
  exact sub_nonneg.mp h

/-- Expansion when one coordinate is shifted. `v k` must vanish, as it
does for the signed row based at `k`. -/
lemma shift_coord {I : Finset ι} {k : ι} (hk : k ∈ I) (v : ι → ℝ) (hz : v k = 0) (t : ℝ) :
    let u i := v i + if i = k then t else 0
    (∑ i ∈ I, u i^2) = (∑ i ∈ I, v i^2) + t^2 ∧
    (∑ i ∈ I, ∑ j ∈ I, u i * F.signedEntry i j * u j) =
      (∑ i ∈ I, ∑ j ∈ I, v i * F.signedEntry i j * v j) + 2*t*(∑ j ∈ I, F.signedEntry k j * v j) := by
  have he (i : ι) : (v i + if i = k then t else 0)^2 = v i^2 + if i = k then t^2 else 0 := by
    by_cases h : i = k <;> simp [h,hz]
  constructor
  · simp only [he,sum_add_distrib,sum_ite_eq',hk,ite_true]
  · have hsym : (∑ i ∈ I, v i * F.signedEntry i k) = ∑ i ∈ I, F.signedEntry k i * v i :=
      sum_congr rfl fun i _ => by rw [F.signed_symm i k,mul_comm]
    have hdiag : F.signedEntry k k = 0 := by simp [signedEntry]
    have row (i : ι) (z : ℝ) :
        (∑ j ∈ I, z * F.signedEntry i j * (v j + if j = k then t else 0)) =
          z * (∑ j ∈ I, F.signedEntry i j * v j) + z * F.signedEntry i k * t := by
      simp only [mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',hk,ite_true,
        mul_sum,mul_assoc]
    have init (i : ι) : (∑ j ∈ I, v i * F.signedEntry i j * v j) =
        v i * (∑ j ∈ I, F.signedEntry i j * v j) := by simp only [mul_sum,mul_assoc]
    simp only [row,init]
    simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',hk,ite_true,
      hdiag,mul_zero,add_zero,← sum_mul,hsym]
    ring

/-- One-sided spectral control implies squared row control without
inverting the normal Gram, even as its smallest eigenvalue tends to zero. -/
theorem squared_row_of_lower {q : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : F.LowerRestricted q c)
    {I : Finset ι} (hI : I.card ≤ q) (hp : Positive I F.covariance) {k : ι} (hk : k ∈ I) :
    (∑ j ∈ I, F.signedEntry k j ^ 2) ≤ c := by
  let v := F.signedEntry k
  have hz : v k = 0 := by simp [v,signedEntry]
  have hl := h I hI (fun i => v i + if i = k then -1 else 0)
  have hu := F.signed_upper hp (fun i => v i + if i = k then c else 0)
  rw [(F.shift_coord hk v hz (-1)).1,(F.shift_coord hk v hz (-1)).2] at hl
  rw [(F.shift_coord hk v hz c).1,(F.shift_coord hk v hz c).2] at hu
  have hd : (∑ j ∈ I, F.signedEntry k j * v j) = ∑ j ∈ I, v j ^ 2 := by simp [v,sq]
  rw [hd] at hl hu
  change (∑ j ∈ I, v j ^ 2) ≤ c
  apply le_of_mul_le_mul_left _ (show 0 < 1+c by positivity)
  linarith only [hl,hu]

end PachSelection.FacetWeights
