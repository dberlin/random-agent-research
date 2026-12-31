module

public import PlackettSquare
public import PlackettTest

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix MeasureTheory
variable {κ τ : Type} [Fintype κ] [Fintype τ] (e : Fin 2 ⊕ τ ≃ κ)

def splitPair : ((Fin 2 → ℝ) × (τ → ℝ)) ≃ᵐ (κ → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ τ => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e)

lemma split_preserving : MeasurePreserving (splitPair e) :=
  (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 2 ⊕ τ => ℝ)).trans
    (volume_measurePreserving_piCongrLeft (fun _ : κ => ℝ) e)

omit [Fintype κ] [Fintype τ] in
lemma read_left (v : Fin 2 → ℝ) (w : τ → ℝ) (i : Fin 2) :
    splitPair e (v,w) (e (.inl i)) = v i := by
  simp only [splitPair,MeasurableEquiv.trans_apply,MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
  rfl

omit [Fintype κ] [Fintype τ] in
lemma read_right (v : Fin 2 → ℝ) (w : τ → ℝ) (i : τ) :
    splitPair e (v,w) (e (.inr i)) = w i := by
  simp only [splitPair,MeasurableEquiv.trans_apply,MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
  rfl

lemma mask_split (b : Bool) (v : Fin 2 → ℝ) (w : τ → ℝ) :
    mask b (splitPair e (v,w)) = (mask b w * gate b (v 0)) * gate b (v 1) := by
  cases b
  · simp [mask,gate]
  · simp only [mask,gate,ite_true,positiveMask]
    rw [← e.prod_comp,Fintype.prod_sum_type,Fin.prod_univ_two]
    simp only [read_left,read_right]
    ring

omit [Fintype κ] [Fintype τ] in
lemma two_lines [DecidableEq κ] (v : Fin 2 → ℝ) (w : τ → ℝ) :
    splitPair e (v,w) =
      line (line (splitPair e (0,w)) (e (.inl 0)) (v 0)) (e (.inl 1)) (v 1) := by
  ext i
  obtain ⟨a,rfl⟩ := e.surjective i
  cases a with
  | inl i => fin_cases i <;> simp [line,read_left]
  | inr i => simp [line,read_right]

lemma two_integrals {f : (κ → ℝ) → ℝ} (hf : Integrable f) :
    (∫ x, f x) = ∫ w : τ → ℝ, ∫ p : ℝ × ℝ,
      f (splitPair e (MeasurableEquiv.finTwoArrow.symm p,w)) := by
  have hi := ((split_preserving e).integrable_comp_emb (splitPair e).measurableEmbedding).mpr hf
  rw [← (split_preserving e).integral_comp']
  refine (integral_prod_symm _ hi).trans ?_
  exact integral_congr_ae (.of_forall fun w =>
    ((volume_preserving_finTwoArrow ℝ).symm.integral_comp' (fun v => f (splitPair e (v,w)))).symm)

lemma inner_int {f : (κ → ℝ) → ℝ} (hf : Integrable f) :
    ∀ᵐ w : τ → ℝ ∂volume, Integrable (fun p : ℝ × ℝ =>
      f (splitPair e (MeasurableEquiv.finTwoArrow.symm p,w))) := by
  have hi := ((split_preserving e).integrable_comp_emb (splitPair e).measurableEmbedding).mpr hf
  filter_upwards [hi.prod_left_ae] with w hw
  exact ((volume_preserving_finTwoArrow ℝ).symm.integrable_comp_emb
    MeasurableEquiv.finTwoArrow.symm.measurableEmbedding).mpr hw

end PachSelection.Orthant.Flux
