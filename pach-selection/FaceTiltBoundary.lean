module

public import FaceTiltSlice

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix Finset Real MeasureTheory
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι}

lemma halfBell_pair_int (c : ℝ) : Integrable (fun p : ℝ × ℝ => c*(halfBell p.1*halfBell p.2)) := by
  by_cases h : c = 0
  · simp [h]
  by_contra hn
  exact (mul_ne_zero (div_ne_zero pi_pos.ne' (by norm_num)) h) ((halfBell_pair c).symm.trans (integral_undef hn))

lemma boundary_cost (ha : Positive I A) (hn : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → A i j ≤ 0)
    (hd : ∀ i ∈ I, A i i = 1) (i j : ↥I) (ne : i ≠ j) :
    test true (kernel I A) ≤ π/2*test true (mixed (block I A)⁻¹ i j) := by
  let e := pivot i j ne
  let P := (block I A)⁻¹
  let f (x : ↥I → ℝ) := mask true x*bell P x
  have hp := block_posDef ha
  have hn' (a b : ↥I) (hab : a ≠ b) : block I A a b ≤ 0 :=
    hn a a.property b b.property (fun h => hab (Subtype.ext h))
  have h₀ : ∀ a b, 0 ≤ P a b := precision_nonneg hp hn'
  have h₁ : ∀ a, 1 ≤ P a a := precision_diagonal hp hn' (fun a => hd a a.property)
  have hi : Integrable f := masked true (bell_integrable hp.inv)
  let R := remaining i j
  let B := conditional A i j
  have hs : (block R B).PosDef := (conditioning ha i j ne).2.1
  have he (w : ↥R → ℝ) : bell P (splitPair e (0,w)) = kernel R B w := by
    rw [bell,restrict_quad e (conditioning ha i j ne).2.2.2]
    rfl
  have hg : Integrable (fun w => mask true w*kernel R B w) := masked true (bell_integrable hs.inv)
  rw [conditioned_face ha i j ne,show boundary true = 1 by rfl,one_mul]
  change (∫ x, f x) ≤ π/2*∫ w, mask true w*kernel R B w
  rw [two_integrals e hi,← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun w => integral_nonneg fun p => ?_)
    (hg.const_mul _) (.of_forall fun w => ?_)
  · unfold f
    exact mul_nonneg (prod_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) (exp_pos _).le
  change (∫ p : ℝ × ℝ, f (splitPair e (MeasurableEquiv.finTwoArrow.symm p,w))) ≤
    π/2*(mask true w*kernel R B w)
  rw [← he w,← halfBell_pair]
  refine integral_mono_of_nonneg (.of_forall fun p => ?_) (halfBell_pair_int _)
    (.of_forall fun p => slice_upper hp.inv h₀ h₁ e w p)
  unfold f
  exact mul_nonneg (prod_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) (exp_pos _).le

theorem factor_lower (ha : Positive I A) (hn : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → A i j ≤ 0)
    (hd : ∀ i ∈ I, A i i = 1) (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) (hij : i ≠ j) :
    ratio I A ≤ Orthant.factor I A i j := by
  let a : ↥I := ⟨i,hi⟩
  let b : ↥I := ⟨j,hj⟩
  have ne : a ≠ b := fun h => hij (congrArg Subtype.val h)
  have hp := mass_pos (block_posDef ha)
  have he := offDiagonal ha a b ne
  have ht := boundary_cost ha hn hd a b ne
  rw [ratio,probability_eq]
  change _ ≤ Orthant.factor I A a b
  rw [← div_le_div_iff_of_pos_right pi_pos,← he]
  field_simp
  linarith only [ht]

end PachSelection.Orthant.Flux
