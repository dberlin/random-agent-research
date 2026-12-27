module

public import MoveProduct
public import MoveMoments

@[expose] public section
noncomputable section
namespace Move
open JumpCharge MeasureTheory Finset
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : ℝ} {d k : ℕ}

/-- The probability that at least one of the independent trials succeeds. -/
def hit (s : Finset I) (f : I → ℝ) := 1 - ∏ i ∈ s, (1-f i)

omit [Fintype I] in
theorem hit_bounds (s : Finset I) (f : I → ℝ) (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ hit s f ∧ hit s f ≤ 1 ∧ hit s f ≤ ∑ i ∈ s, f i ∧
    (∑ i ∈ s, f i) ≤ (1 + ∑ i ∈ s, f i) * hit s f := by
  induction s using Finset.induction_on with
  | empty => simp [hit]
  | insert i s hi ih =>
    have he : hit (insert i s) f = hit s f + (1-hit s f)*f i := by rw [hit,hit,prod_insert hi]; ring
    rw [he,sum_insert hi]
    obtain ⟨h₀,h₁,h₂,h₃⟩ := ih
    obtain ⟨ha,hb⟩ := h i
    have hp := mul_nonneg (sub_nonneg.mpr h₁) ha
    have hq := mul_nonneg (add_nonneg ha (sum_nonneg (s := s) fun i _ => (h i).1)) hp
    exact ⟨by linarith, by nlinarith, by nlinarith, by linarith only [h₃,hq]⟩

variable [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
  {P : Config X → E} {W : Config X → F}

def branch (P : Config X → E) (x : Config X) (i : I) (u : X i) :=
  D (P x) (P (Function.update x i u))

def productLocal (P : Config X → E) (x : Config X) :=
  ∑ i, ∫ u, branch P x i u ∂μ i

omit [Fintype I] [InnerProductSpace ℝ E] in
theorem branch_meas (hm : StronglyMeasurable P) (i : I) :
    Measurable (fun b : Config X × X i => branch P b.1 i b.2) := by
  have hu : Measurable (fun b : Config X × X i => Function.update b.1 i b.2) := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases he : j = i
    · subst j; simp only [Function.update_self]; exact measurable_snd
    · simpa [Function.update_of_ne he,Function.comp_def] using (measurable_pi_apply j).comp
        (measurable_fst (α := Config X) (β := X i))
  have h₁ : StronglyMeasurable (fun b : Config X × X i => P b.1) := hm.comp_measurable measurable_fst
  have h₂ := hm.comp_measurable hu
  exact ((h₁.sub h₂).norm.measurable.pow_const 2).div
    ((h₁.norm.measurable.pow_const 2).add (h₂.norm.measurable.pow_const 2))

omit [InnerProductSpace ℝ E] in
theorem product_trial (hm : StronglyMeasurable P) (hK : 1 ≤ K) (x : Config X) :
    (if K ≤ productLocal μ P x then (1 : ℝ) else 0) ≤ 3 *
      (∫ y, hit univ (fun i => branch P x i (y i)/(2*K)) ∂Measure.pi μ) := by
  let g (i : I) := ∫ u, branch P x i u ∂μ i
  have hk : 0 < K := by linarith
  have hi (i : I) : Integrable (branch P x i) (μ i) := by
    have he : Measurable (branch P x i) := (branch_meas hm i).comp (measurable_const.prodMk measurable_id)
    refine (integrable_const (2 : ℝ)).mono' he.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ branch P x i u from D_nonneg _ _)]
    exact D_le_two _ _
  have hb (i : I) : 0 ≤ g i / (2*K) ∧ g i / (2*K) ≤ 1 := by
    refine ⟨div_nonneg (integral_nonneg fun _ => D_nonneg _ _) (by positivity), ?_⟩
    have h := integral_mono (hi i) (integrable_const (2 : ℝ)) (fun _ => D_le_two _ _)
    simp only [integral_const,probReal_univ,one_smul] at h
    exact (div_le_iff₀ (by positivity)).mpr (by unfold g; linarith)
  have hg (i : I) : Integrable (fun u => 1 - branch P x i u/(2*K)) (μ i) :=
    (integrable_const _).sub ((hi i).div_const _)
  have hp : Integrable (fun y : Config X => ∏ i, (1-branch P x i (y i)/(2*K))) (Measure.pi μ) := by
    exact Integrable.fintype_prod_dep (fun i => hg i)
  have he (i : I) : (∫ u, 1 - branch P x i u/(2*K) ∂μ i) = 1 - g i/(2*K) := by
    rw [integral_sub (integrable_const _) ((hi i).div_const _), integral_div]
    simp [g]
  have hx : (∫ y, hit univ (fun i => branch P x i (y i)/(2*K)) ∂Measure.pi μ) =
      hit univ (fun i => g i/(2*K)) := by
    rw [show (fun y : Config X => hit univ (fun i => branch P x i (y i)/(2*K))) =
      (fun y => 1 - ∏ i, (1-branch P x i (y i)/(2*K))) from rfl]
    rw [integral_sub (integrable_const _) hp, integral_fintype_prod_eq_prod (fun i u => 1 - branch P x i u/(2*K))]
    simp [he,hit]
  rw [hx]
  obtain ⟨h₀,h₁,_,h₂⟩ := hit_bounds univ _ hb
  split
  · rename_i h
    rw [← sum_div] at h₂
    have hs : 1/2 ≤ (∑ i, g i)/(2*K) := (le_div_iff₀ (by positivity)).mpr (by
      change K ≤ ∑ i, g i at h; linarith)
    nlinarith
  · positivity

theorem product_tail (hp : RationalWalsh.Degree d P) (hd : 1 ≤ d) (hm : StronglyMeasurable P)
    (hw : RationalWalsh.Degree k W) (hi : Integrable (fun x => ‖W x‖^2) (Measure.pi μ))
    (hz : 0 < ∫ x, ‖W x‖^2 ∂Measure.pi μ) (hK : 0 < K) :
    (∫ x, ‖W x‖^2 * (if K ≤ productLocal μ P x then 1 else 0) ∂Measure.pi μ) /
      (∫ x, ‖W x‖^2 ∂Measure.pi μ) ≤ 18*C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)/K) := by
  let g (b : Config X × Config X) := hit univ (fun i => branch P b.1 i (b.2 i)/(2*K))
  let w (x : Config X) := ‖W x‖^2
  let B := 6*C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)/K)
  have hc := C_pos
  have hb : 0 ≤ B := by unfold B; positivity
  let r (x : Config X) := w x * (if K ≤ productLocal μ P x then (1 : ℝ) else 0)
  apply (div_le_iff₀ hz).mpr
  by_cases hr : Integrable r (Measure.pi μ)
  case neg => rw [integral_undef hr]; positivity
  by_cases h : 1 ≤ K
  case neg =>
    have hh : 1 ≤ Real.sqrt (((k : ℝ)+1)/K) := by
      simpa using Real.sqrt_le_sqrt (show 1 ≤ ((k : ℝ)+1)/K from (le_div_iff₀ hK).mpr (by linarith))
    refine (integral_mono hr hi ?_).trans (le_mul_of_one_le_left hz.le ?_)
    · intro x; unfold r w; split <;> simp
    · rw [mul_assoc 18 C]; exact one_le_mul_of_one_le_of_one_le (by linarith [degree_one hd]) hh
  have bound (b : Config X × Config X) := hit_bounds univ
    (fun i => branch P b.1 i (b.2 i)/(2*K)) (fun i =>
      ⟨div_nonneg (D_nonneg _ _) (by positivity),(div_le_iff₀ (by positivity)).mpr
        ((D_le_two _ _).trans (by linarith))⟩)
  have hg : Measurable g := by
    have ht (i : I) : Measurable (fun b : Config X × Config X => branch P b.1 i (b.2 i)) :=
      (branch_meas hm i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    exact measurable_const.sub (Finset.measurable_prod _ fun i _ => measurable_const.sub ((ht i).div_const _))
  let j (b : Config X × Config X) := w b.1 * g b
  have hj : Integrable j ((Measure.pi μ).prod (Measure.pi μ)) := by
    have hh := (measurePreserving_fst (ν := Measure.pi μ)).integrable_comp_of_integrable hi
    refine hh.mono' (hh.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun b => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (bound b).1)]
    exact mul_le_of_le_one_right (sq_nonneg _) (bound b).2.1
  have hj' : (∫ b, j b ∂(Measure.pi μ).prod (Measure.pi μ)) ≤ B * (∫ x, w x ∂Measure.pi μ) := by
    apply average_bound μ hi (fun _ => sq_nonneg _) hb
    intro b
    let Q := fun z => P (choose b z)
    let V := fun z => W (choose b z)
    have q := selector_poly hp b
    have v := selector_poly hw b
    have ht := integrate (W := V) (f := localSum Q univ)
      (A := 3*C*(d : ℝ)^2*Real.sqrt ((k : ℝ)+1)) (by positivity) (local_nonneg Q univ)
      (fun t ht => by
        simpa only [Real.sqrt_div (by positivity : 0 ≤ (k : ℝ)+1),mul_div_assoc] using relative_tail q hd v ht)
      hK.le
    refine (expect_le_expect (g := fun z => ‖V z‖^2 * (min K (localSum Q univ z) / K)) ?_).trans ?_
    · intro z _
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have he (i : I) : branch P (exchange z b).1 i ((exchange z b).2 i) = detector Q i z := by
        have hu : Function.update (exchange z b).1 i ((exchange z b).2 i) = choose b (toggle i z) := by
          funext l
          by_cases hl : l = i
          · subst l; simp [exchange,choose,toggle]
          · simp [hl,exchange,choose,toggle]
        rw [branch,hu]; rfl
      have hh := bound (exchange z b)
      simp only [he] at hh
      unfold g
      simp only [he]
      rw [le_div_iff₀ hK]
      refine le_min (mul_le_of_le_one_left hK.le hh.2.1) ?_
      have hu := hh.2.2.1
      rw [← sum_div, le_div_iff₀ (by positivity)] at hu
      refine le_trans ?_ hu
      nlinarith [hh.1]
    · have ha := unnormalize ht
      simp only [← mul_div_assoc, ← expect_div]
      refine (div_le_div_of_nonneg_right ha hK.le).trans_eq ?_
      change _ = B * size V
      unfold B
      rw [Real.sqrt_div (by positivity)]
      have hk : 0 < Real.sqrt K := by positivity
      conv_lhs => rhs; rw [← Real.sq_sqrt hK.le]
      field_simp
      ring
  have hs : (∫ x, r x ∂Measure.pi μ) ≤ 3 * (∫ b, j b ∂(Measure.pi μ).prod (Measure.pi μ)) := by
    rw [integral_prod _ hj, ← integral_const_mul]
    apply integral_mono hr (hj.integral_prod_left.const_mul _)
    intro x
    dsimp only [r,j]
    rw [integral_const_mul,mul_left_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (product_trial μ hm h x) (sq_nonneg _)
  exact hs.trans ((mul_le_mul_of_nonneg_left hj' (by norm_num : (0 : ℝ) ≤ 3)).trans_eq
    (by unfold B w; ring))

end Move
#print axioms Move.product_tail
