module

public import Move
public import MoveSelector

@[expose] public section
noncomputable section
namespace Move
open JumpCharge MeasureTheory Finset
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {p ε : ℝ} {d k : ℕ}

omit [InnerProductSpace ℝ F] in
theorem unnormalize {V : Cube I → F} {f : Cube I → ℝ} {B : ℝ}
    (h : weighted V f ≤ B) : (𝔼 x, ‖V x‖ ^ 2 * f x) ≤ B * size V := by
  rcases (size_nonneg V).eq_or_lt with hz|hz
  · have he := hz.symm
    rw [size,expect_eq_sum_div_card,div_eq_zero_iff] at he
    have hv (x : Cube I) : ‖V x‖^2 = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp (he.resolve_right (by simp)) x (mem_univ x)
    simp only [hv, zero_mul,expect_const univ_nonempty,← hz,mul_zero,le_refl]
  exact (div_le_iff₀ hz).mp h

variable [∀ i, MeasurableSpace (X i)]

structure OutsideLaw (m : Config X → Finset I → ℝ) (p : ℝ) : Prop where
  measurable : ∀ H, Measurable (fun x => m x H)
  nonneg : ∀ x H, 0 ≤ m x H
  total : ∀ x, ∑ H, m x H = 1
  exterior : ∀ x y H, m (replace x y H) H = m x H
  site : ∀ x i, (∑ H, if i ∈ H then m x H else 0) ≤ p

variable {m : Config X → Finset I → ℝ} {P : Config X → E} {W : Config X → F}

theorem OutsideLaw.selector (hm : OutsideLaw m p) (b : Config X × Config X) :
    Mask (fun z => m (choose b z)) p where
  nonneg z := hm.nonneg _
  total z := hm.total _
  outside z H y := by
    have he : choose b (overwrite z H y) = replace (choose b z) (choose b y) H := by
      funext i; by_cases hi : i ∈ H <;> simp [replace,choose,overwrite,hi]
    rw [he,hm.exterior]
  site z := hm.site _

variable (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- An independent pair of original product samples. Only `H` is copied from
sample two; the choice probabilities and the weight see sample one alone. -/
def productProb (W : Config X → F) (P : Config X → E) (m : Config X → Finset I → ℝ)
    (test : E → E → ℝ) :=
  (∫ b, ‖W b.1‖^2 * (∑ H, m b.1 H * test (P b.1) (P (replace b.1 b.2 H)))
      ∂(Measure.pi μ).prod (Measure.pi μ)) / (∫ x, ‖W x‖^2 ∂Measure.pi μ)

theorem product_resampling (hp : RationalWalsh.Degree d P) (hd : 1 ≤ d)
    (hw : RationalWalsh.Degree k W) (hi : Integrable (fun x => ‖W x‖^2) (Measure.pi μ))
    (hz : 0 < ∫ x, ‖W x‖^2 ∂Measure.pi μ) (hm : OutsideLaw m p)
    (h : 0 ≤ p) (hε : 0 < ε) (hε' : ε ≤ 1) :
    productProb μ W P m (cost ε) ≤ 192*C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)*p)/ε ∧
    productProb μ W P m (relativeMove ε) ≤ 384*C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)*p)/ε := by
  have hc := C_pos
  have he (b : Config X × Config X) := (hm.selector b).movement (reverse I) (selector_poly hp b) hd
    (selector_poly hw b) h hε hε'
  constructor
  · apply (div_le_iff₀ hz).mpr
    apply average_bound μ hi (fun _ => sq_nonneg _) (by positivity)
    intro b
    simp only [switch]
    exact unnormalize (V := fun z => W (choose b z))
      (f := fun z => ∑ H, m (choose b z) H * cost ε (P (choose b z)) (P (choose b (flip z H)))) (he b).1
  · apply (div_le_iff₀ hz).mpr
    apply average_bound μ hi (fun _ => sq_nonneg _) (by positivity)
    intro b
    simp only [switch]
    exact unnormalize (V := fun z => W (choose b z))
      (f := fun z => ∑ H, m (choose b z) H * relativeMove ε (P (choose b z)) (P (choose b (flip z H)))) (he b).2

end Move
#check Move.product_resampling
#print axioms Move.product_resampling
