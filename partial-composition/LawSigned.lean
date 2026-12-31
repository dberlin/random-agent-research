module

public import LawParity

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Finite
open Filter Topology
open scoped Real
variable {I : Type} [Fintype I] {w b : I → ℝ} {A d : ℝ}

private lemma closed_bound (hw : ∀ i, 0 < w i) (hn : ∀ i, 0 ≤ b i) (hb : ∀ i, b i ≤ 1)
    (hd : 0 ≤ d) (ha : 0 < A) (gap : d + A < totalS w b) :
    1 - π^2 * totalT w b ^ 2 / (2*A^2) ≤ approxError .unconstrained w b d := by
  unfold approxError
  refine le_csInf ⟨_,fun _ => 1,⟨hasWeightedDeg_const hd 1,trivial⟩,rfl⟩ ?_
  rintro e ⟨f,hf,rfl⟩
  let c (t : ℝ) (i : I) := t * b i
  have done : c 1 = b := funext fun i => one_mul (b i)
  have center : Continuous (fun t => totalS w (c t)) := by
    unfold totalS totalR coordS c
    fun_prop
  have lower : Continuous (fun t => 1 - π^2 * totalT w (c t) ^ 2 / (2*A^2)) := by
    unfold totalT c
    fun_prop
  have upper : Continuous (fun t => unifAvg (fun x => |f x-prodDensity (c t) x|)) := by
    unfold unifAvg prodDensity c
    fun_prop
  have near : ∀ᶠ t in 𝓝[<] (1:ℝ), d+A < totalS w (c t) :=
    (center.continuousWithinAt.tendsto).eventually (lt_mem_nhds (by rw [done]; exact gap))
  have pos : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  rw [← done]
  refine le_of_tendsto_of_tendsto (lower.tendsto 1 |>.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)))
    (upper.tendsto 1 |>.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [near,pos,self_mem_nhdsWithin] with t ht ht₀ ht₁
  have h₀ (i) : 0 ≤ c t i := mul_nonneg ht₀.le (hn i)
  have h₁ (i) : c t i < 1 := (mul_le_of_le_one_right ht₀.le (hb i)).trans_lt ht₁
  obtain ⟨g,hg,deg,price⟩ := sharp_parity hw h₀ h₁ ha
  have hlt : d + (totalR w (c t) + A) < totalW w := by unfold totalS at ht; linarith
  exact price.trans ((approxError_ge_of_parity_test hd hlt hg deg).trans (approxError_le_of_feasible hf))

/-- The finite lower estimate in error form, including signed and
    deterministic coordinates. The cost comparison is strict. -/
theorem signed_bound (hw : ∀ i, 0 < w i) (hb : ∀ i, |b i| ≤ 1)
    (hd : 0 ≤ d) (ha : 0 < A) (gap : d + A < totalS w b) :
    1 - π^2 * totalT w b ^ 2 / (2*A^2) ≤ approxError .unconstrained w b d := by
  have h : d + A < totalS w (fun i => |b i|) := by
    simpa only [totalS,totalR,coordS,sq_abs] using gap
  have e := closed_bound hw (fun i => abs_nonneg (b i)) hb hd ha h
  rw [approxError_abs_bias] at e
  simpa only [totalT,sq_abs] using e

end PartialComposition.ProductLaw.Finite
