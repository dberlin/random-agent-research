module

public import ChartIdent
public import ChartTransfer

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartConcentration
open Module MeasureTheory ChartIdent Real Finset
open AngularLoss hiding exitH

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Basis (Fin n) ℝ E} {r : ℝ}

theorem realized_ae (hn : 3 < n) (B : Basis (Fin n) ℝ E) (i : Fin n) :
    ∀ᵐ v ∂law B, Realized B i (c B i v) := by
  have hp : 0 < (n:ℝ) := by positivity
  have ha : ∀ᵐ v ∂law B, v ∈ positiveCone n := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    rw [orthant_eq_positiveCone]
    exact ae_restrict_mem open_positiveCone.measurableSet
  filter_upwards [ha] with v hv
  have hmem : deleteCoord i v ∈ freedCone i := by
    intro j hji
    simpa [deleteCoord,Pi.single_eq_of_ne hji] using hv j
  have hi : deleteCoord i v i = 0 := by simp [deleteCoord]
  have hnz : deleteCoord i v ≠ 0 := by
    have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    obtain ⟨j,hj⟩ := exists_ne i
    exact fun he => (hmem j hj).ne' (congrFun he j)
  refine ⟨deleteCoord i v,hmem,hi,hnz,?_⟩
  rw [c,mul_div_cancel₀ _ (sqrt_pos_of_pos hp).ne']
  simp only [D,exitX,show deleteCoord i (deleteCoord i v) = deleteCoord i v by
    conv_lhs => rw [deleteCoord,hi,zero_smul,sub_zero]]

variable (h : Initial n r) (hb : ∀ i, ‖B i‖ = 1) (hc : SignedCondition B r)
  (hK : 1 < capParameter n r)

include hc hK in
theorem signed_one : Signed (SignedSurvival.matrix B) 1 := by
  intro x
  exact (mul_le_mul_of_nonneg_right hK.le (sq_nonneg _)).trans
    (chamber_signed hc (show capParameter n r = n * cos r ^ 2 from rfl) 0 0 x)

include hb hc in
theorem Realized.lower {i : Fin n} {x : ℝ} (hw : Realized B i x) : 2*cos r^2-1 ≤ x := by
  obtain ⟨z,hz,_,hne,rfl⟩ := hw.face
  exact (axis_signed hc).exit_cosine (sq_nonneg _) hb i z hz hne

include hb hc hK in
theorem Initial.exitLaw : ExitLaw (law B) (c B) B h.ref (ChartCentroid.mean B)
    (rayMean (basisForm B)) := by
  have hn := h.dim
  have hs := signed_one hc hK
  have hμ := prob hn hs
  have hp : 0 < (n:ℝ) := by positivity
  have he := sum_psi hn hs hb
  simp only [mean_psi hn hs hb] at he
  refine exitLaw_of_curvature hn h.ht h.hk h.test (c B) ?_
    (fun i => (good_h hn hs hb i).integrable hn hs)
    (fun i => (good_ell hn hs hb i).integrable hn hs)
    (fun i => (good_psi hn hs hb i).integrable hn hs)
    (mean_h hn hs hb) (mean_ell hn hs hb) (mean_psi hn hs hb) he (ChartCentroid.product hs hp)
  intro i
  filter_upwards [realized_ae hn B i,ae_nonneg B] with v hv hv'
  have hm := c_mem hn hs hb i hv'
  exact ⟨hm,h.curve _ hm (hv.lower hb hc)⟩

/-- A certificate for a scalar exit error needs only a pointwise inequality.
The `Window` gives its total budget on the probability law of this simplex. -/
structure Error (h : Initial n r) (lo : ℝ) (F : ℝ → ℝ) (e : ℝ) : Prop where
  positive : 0 ≤ e
  test : ∃ A : ℝ, A^2*h.ref.fSq h.Δ ≤ e^2 ∧
    ∀ x ∈ Set.Ioo (-1:ℝ) 1, lo ≤ x → F x ^ 2 ≤ A^2*exitP h.ref x

include hb hc hK in
theorem Initial.Window.error {h : Initial n r} (hw : h.Window B) {F : ℝ → ℝ} {e : ℝ}
    {lo : ℝ} (hl : ∀ i x, Realized B i x → lo ≤ x)
    (test : Error h lo F e) (hf : ∀ i, Good (fun v => F (c B i v))) :
    (∑ i, ∫ v, F (c B i v)^2 ∂law B) ≤ e^2 := by
  have hs := signed_one hc hK
  have hμ := prob h.dim hs
  have m := h.exitLaw hb hc hK
  obtain ⟨A,he,hA⟩ := test.test
  apply le_trans _ ((mul_le_mul_of_nonneg_left hw.price (sq_nonneg A)).trans he)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← (m.mean_P i).2,← integral_const_mul]
  have hint : Integrable (fun v => F (c B i v)^2) (law B) := by
    simp only [sq]; exact ((hf i).mul (hf i)).integrable h.dim hs
  apply integral_mono_ae hint ((m.mean_P i).1.const_mul _)
  filter_upwards [realized_ae h.dim B i,ae_nonneg B] with v hv hv'
  exact hA _ (c_mem h.dim hs hb i hv') (hl i _ hv)

end SphericalCovering.ChartConcentration
