module

public import ProductLawForward

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Finite
open Finset
open scoped Classical
variable {I : Type} [Fintype I] {b : I → ℝ}

/-- One centered spectral increment, before multiplying by its cost. -/
def jump (b : I → ℝ) (i : I) (J : Finset I) : ℝ :=
  if i ∈ J then coordS b i + 1 else coordS b i - 1

private lemma factors (hb : ∀ i, |b i| ≤ 1) (a c : I → ℝ) :
    (∑ J : Finset I, spectralMass b J * ∏ i, if i ∈ J then a i else c i) =
      ∏ i, ((1-coordS b i)/2*a i + (1+coordS b i)/2*c i) := by
  rw [Fintype.prod_add]
  refine sum_congr rfl fun J _ => ?_
  rw [spectralMass,walshCoeff_sqrtDensity_sq hb,← prod_mul_distrib,← prod_mul_prod_compl J]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi,ite_eq_left hi]
  · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_compl.mp hi),ite_eq_right (mem_compl.mp hi)]

private def probe (i : I) (a : ℝ) (j : I) : ℝ := if i = j then a else 1

private lemma one_site (hb : ∀ i, |b i| ≤ 1) (i : I) (a c : ℝ) :
    (∑ J : Finset I, spectralMass b J * (if i ∈ J then a else c)) =
      (1-coordS b i)/2*a + (1+coordS b i)/2*c := by
  have eq (J : Finset I) : (∏ j, if j ∈ J then probe i a j else probe i c j) =
      if i ∈ J then a else c := by
    rw [prod_eq_single i]
    · simp [probe]
    · intro j _ hji
      simp [probe,hji.symm]
    · simp
  have h := factors hb (probe i a) (probe i c)
  simp_rw [eq] at h
  rw [h,prod_eq_single i]
  · simp [probe]
  · intro j _ hji
    simp only [probe,ite_eq_right hji.symm]
    ring
  · simp

theorem centered (hb : ∀ i, |b i| ≤ 1) (i : I) :
    ∑ J, spectralMass b J * jump b i J = 0 := by
  unfold jump
  rw [one_site hb]
  ring

lemma diagonal (hb : ∀ i, |b i| ≤ 1) (i : I) :
    ∑ J, spectralMass b J * (jump b i J * jump b i J) = b i ^ 2 := by
  have h : coordS b i ^ 2 = 1 - b i ^ 2 := by
    have t := sq_le_sq.mpr (show |b i| ≤ |(1:ℝ)| by simpa using hb i)
    exact Real.sq_sqrt (by linarith)
  have eq (J : Finset I) : jump b i J * jump b i J =
      if i ∈ J then (coordS b i + 1)^2 else (coordS b i - 1)^2 := by
    unfold jump
    split <;> exact (sq _).symm
  simp_rw [eq]
  rw [one_site hb]
  linarith only [h]

private lemma product_probe (b : I → ℝ) (i : I) (J : Finset I) :
    (∏ j, if j ∈ J then probe i (coordS b i+1) j else probe i (coordS b i-1) j) = jump b i J := by
  rw [prod_eq_single i]
  · simp [probe,jump]
  · intro j _ hji
    simp [probe,hji.symm]
  · simp

theorem off_diagonal (hb : ∀ i, |b i| ≤ 1) {i j : I} (ne : i ≠ j) :
    ∑ J, spectralMass b J * (jump b i J * jump b j J) = 0 := by
  let a (i : I) := probe i (coordS b i+1)
  let c (i : I) := probe i (coordS b i-1)
  refine (show _ = ∑ J : Finset I, spectralMass b J *
    ∏ l, (if l ∈ J then a i l*a j l else c i l*c j l) from ?_).trans ?_
  · refine sum_congr rfl fun J _ => ?_
    rw [← product_probe b i J,← product_probe b j J,← prod_mul_distrib]
    exact congrArg (spectralMass b J * ·) (prod_congr rfl fun l _ => by split <;> rfl)
  · rw [factors hb]
    apply prod_eq_zero (mem_univ i)
    simp only [a,c,probe,ite_true,ite_eq_right ne.symm]
    ring

end PartialComposition.ProductLaw.Finite
