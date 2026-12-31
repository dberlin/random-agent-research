module

public import LawRestore
public import LawMinimum
public import LawParity
public import TiltSubcube

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Finite
open Finset
open scoped Classical Real
variable {I : Type} [Fintype I] {w b : I → ℝ}

/-- Only signs which actually vary contribute to this scale. -/
def reducedT (w b : I → ℝ) := totalT (fun i : {i // |b i| < 1} => w i.val) (fun i => b i.val)

lemma split_R (hb : ∀ i, |b i| ≤ 1) (w : I → ℝ) : totalR w b =
    totalR (fun i : {i // |b i| < 1} => w i.val) (fun i => b i.val) := by
  rw [totalR,← Fintype.sum_subtype_add_sum_subtype (fun i => |b i| < 1)]
  have e : (∑ i : {i // ¬ |b i| < 1}, w i.val*coordS b i.val) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have h := (hb i.val).antisymm (not_lt.mp i.property)
    rw [coordS,← sq_abs,h,one_pow,sub_self,Real.sqrt_zero,mul_zero]
  rw [e,add_zero]
  rfl

lemma precise_upper (hw : ∀ i, 0 < w i) (hb : ∀ i, |b i| ≤ 1) {ε : ℝ}
    (he : 0 < ε) (he' : ε < 1) (conv : Convention) :
    totalS w b + Real.sqrt (4/ε^2-1)*reducedT w b ∈ costs conv w b ε := by
  let p (i : I) := |b i| < 1
  let u : {i // p i} → ℝ := fun i => w i.val
  let c : {i // p i} → ℝ := fun i => b i.val
  have hu (i : {i // p i}) : 0 < u i := hw i.val
  obtain ⟨f,fit,err⟩ := witness hu (b := c) (fun i => hb i.val) he he'
  have e : totalS w b + Real.sqrt (4/ε^2-1)*reducedT w b =
      budget u c ε + ∑ i : {i // ¬p i}, w i.val := by
    rw [totalS,split_R hb,totalW,← Fintype.sum_subtype_add_sum_subtype p]
    change (totalW u + _ - totalR u c) + _ * totalT u c = _
    rw [budget,totalS]
    ring
  rw [e]
  refine ⟨add_nonneg (budget_nonnegative hu c ε) (sum_nonneg fun i _ => (hw i.val).le),
    restore p b f,feasible_of_prob (restore_prob p hw hb (fit .prob)),?_⟩
  rw [restore_error p hb]
  exact err

lemma precise_test (hw : ∀ i, 0 < w i) (hb : ∀ i, |b i| ≤ 1) {d A : ℝ}
    (hd : 0 ≤ d) (ha : 0 < A) (gap : d + A < totalS w b) :
    1 - π^2 * reducedT w b ^ 2 / (2*A^2) ≤ approxError .unconstrained w b d := by
  let p (i : I) := |b i| < 1
  let u : {i // p i} → ℝ := fun i => w i.val
  let c : {i // p i} → ℝ := fun i => |b i.val|
  obtain ⟨g,bound,deg,price⟩ := sharp_parity (w := u) (b := c) (fun i => hw i.val)
    (fun i => abs_nonneg _) (fun i => i.property) ha
  have e : totalR w b = totalR u c := by
    rw [split_R hb]
    simp only [totalR,c,coordS,sq_abs]
    rfl
  have h : d + (totalR u c + A) < totalW w := by rw [totalS,e] at gap; linarith
  have t := approxError_ge_of_parity_test (b := fun i => |b i|) hd h
    (g := Tilt.inflate p g) (fun _ => bound _) (Tilt.lift_degree p deg)
  rw [approxError_abs_bias] at t
  change Tilt.value (fun i => |b i|) (Tilt.inflate p g) ≤ _ at t
  rw [Tilt.split_value,prod_eq_one (fun i _ => (hb i.val).antisymm (not_lt.mp i.property)),mul_one] at t
  simpa only [reducedT,totalT,c,u,p,sq_abs] using price.trans t

end PartialComposition.ProductLaw.Finite
