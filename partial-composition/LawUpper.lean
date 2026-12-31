module

public import LawCantelli
public import LawOverlap

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Finite
open Finset
open scoped Classical
variable {I : Type} [Fintype I] {w b : I → ℝ} {ε : ℝ}

def budget (w b : I → ℝ) (ε : ℝ) := totalS w b + Real.sqrt (4/ε^2-1) * totalT w b

lemma budget_nonnegative (hw : ∀ i, 0 < w i) (b : I → ℝ) (ε : ℝ) : 0 ≤ budget w b ε := by
  have le : totalR w b ≤ totalW w := sum_le_sum fun i _ =>
    mul_le_of_le_one_right (hw i).le (Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _)))
  exact add_nonneg (sub_nonneg.mpr le) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma fair (hw : ∀ i, 0 < w i) (hz : totalT w b = 0) : ∀ x, prodDensity b x = 1 := by
  have sq : totalT w b ^ 2 = ∑ i, w i ^ 2 * b i ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)
  rw [hz,zero_pow (by decide : 2 ≠ 0)] at sq
  intro x
  apply prod_eq_one
  intro i _
  have le : w i ^ 2 * b i ^ 2 ≤ 0 := (single_le_sum
    (f := fun j => w j ^ 2 * b j ^ 2) (fun _ _ => by positivity) (mem_univ i)).trans_eq sq.symm
  have zero : b i = 0 := by
    by_contra ne
    exact le.not_gt (mul_pos (pow_pos (hw i) _) (sq_pos_of_ne_zero ne))
  rw [zero,zero_mul,add_zero]

/-- The actual probability density works simultaneously under all four
    conventions. Zero spectral scale and deterministic signs are allowed. -/
theorem witness (hw : ∀ i, 0 < w i) (hb : ∀ i, |b i| ≤ 1) (he : 0 < ε) (he' : ε < 1) :
    ∃ f : Cube I → ℝ, (∀ c, Feasible c w (budget w b ε) f) ∧
      unifAvg (fun x => |f x - prodDensity b x|) ≤ ε := by
  have hd := budget_nonnegative hw b ε
  rcases (show 0 ≤ totalT w b from Real.sqrt_nonneg _).eq_or_lt with hz|ht
  · refine ⟨fun _ => 1,fun _ => feasible_of_prob
      ⟨hasWeightedDeg_const hd 1,fun _ => zero_le_one,unifAvg_const 1⟩,?_⟩
    simp only [fair hw hz.symm,sub_self,abs_zero,unifAvg_const]
    exact he.le
  · let z := Real.sqrt (4/ε^2-1)
    have pos := projectedDensity_mass_pos hb ht (z := z) hd
    have fit := (projectedDensity_normalized hw hb ht (z := z) hd).1
    refine ⟨_,fun _ => feasible_of_prob fit,?_⟩
    have h := (distance w hb z pos).trans (budget_loss hb ht he he')
    exact (le_abs_self _).trans ((sq_le_sq.mp h).trans_eq (abs_of_pos he))

/-- The finite upper endpoint in the product-law theorem, in cost units. -/
theorem upper (hw : ∀ i, 0 < w i) (hb : ∀ i, |b i| ≤ 1)
    (he : 0 < ε) (he' : ε < 1) (conv : Convention) :
    approxError conv w b (totalS w b + Real.sqrt (4/ε^2-1) * totalT w b) ≤ ε := by
  obtain ⟨_,fit,low⟩ := witness hw hb he he'
  exact (approxError_le_of_feasible (fit conv)).trans low

end PartialComposition.ProductLaw.Finite
