module

public import FaceRegularWeighted

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.HalfNormal
open Real Finset MeasureTheory Matrix Flux
variable {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ] {h : ℝ}

lemma weighted_congr (h : ℝ) (e : κ ≃ τ) (x : κ → ℝ) :
    weighted h ((MeasurableEquiv.piCongrLeft (fun _ : τ => ℝ) e) x) = weighted h x := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : τ => ℝ) e
  have he (i : κ) : E x (e i) = x i := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : τ => ℝ) e x i
  change weighted h (E x) = weighted h x
  simp only [weighted,radialWeight,mask,ite_true,positiveMask,bell,quad,one_mulVec,dotProduct]
  rw [← e.prod_comp,← e.sum_comp,← e.sum_comp (fun i => E x i)]
  simp only [he]

lemma mass_congr (h : ℝ) (e : κ ≃ τ) : mass κ h = mass τ h := by
  have he := volume_measurePreserving_piCongrLeft (fun _ : τ => ℝ) e
  rw [mass,mass,← he.integral_comp']
  exact integral_congr_ae (.of_forall fun x => (weighted_congr h e x).symm)

lemma weighted_split (h : ℝ) (x : κ → ℝ) (y : Fin 1 → ℝ) :
    weighted h (Sum.elim x y) = joint h x y := by
  simp only [weighted,joint,radialWeight,mask,ite_true,positiveMask,bell,quad,one_mulVec,dotProduct,
    Fintype.sum_sum_type,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,Fin.sum_univ_one]
  rw [neg_add,add_div,exp_add]
  exact congrArg (fun t => t*tilt h ((∑ i, x i)+y 0)) (mul_mul_mul_comm _ _ _ _)

lemma extend_mass (κ : Type) [Fintype κ] [DecidableEq κ] (hh : 0 < h) :
    step h (Fintype.card κ)*mass κ h*unitMass ≤ mass (κ ⊕ Fin 1) h := by
  have hp := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : κ ⊕ Fin 1 => ℝ)
  have hi := hp.integrable_comp_of_integrable (weighted_int hh)
  have he : (fun p : (κ → ℝ) × (Fin 1 → ℝ) =>
      weighted h ((MeasurableEquiv.sumPiEquivProdPi (fun _ : κ ⊕ Fin 1 => ℝ)).symm p)) =
      fun p => joint h p.1 p.2 := funext fun p => weighted_split h p.1 p.2
  change _ ≤ ∫ x : (κ ⊕ Fin 1) → ℝ, weighted h x
  rw [← hp.integral_comp',he]
  unfold Function.comp at hi
  rw [he] at hi
  exact joint_integral hh hi

lemma iter_step (hh : 0 < h) (k r : ℕ) :
    exp (-(((k:ℝ)+r)^2-(k:ℝ)^2)/(2*h))*mass (Fin k) h*unitMass^r ≤ mass (Fin (k+r)) h := by
  induction r with
  | zero => simp
  | succ r ih =>
    let e : Fin (k+r) ⊕ Fin 1 ≃ Fin (k+r.succ) := Fintype.equivOfCardEq (by simp; omega)
    have he := extend_mass (Fin (k+r)) hh
    rw [mass_congr h e,Fintype.card_fin] at he
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih
      (show 0 ≤ step h ((k+r:ℕ):ℝ) from (exp_pos _).le)) unitMass_pos.le
    refine le_trans (le_of_eq ?_) (ht.trans he)
    rw [step,Nat.cast_succ r,Nat.cast_add k r,pow_succ unitMass r]
    have hx : -(((k:ℝ)+(r+1))^2-(k:ℝ)^2)/(2*h) = -(2*((k:ℝ)+r)+1)/(2*h)+
        -(((k:ℝ)+r)^2-(k:ℝ)^2)/(2*h) := by ring
    rw [hx,exp_add]
    ring

theorem mass_ratio {k q r : ℕ} (hh : 0 < h) (hk : Fintype.card κ = k) (hq : Fintype.card τ = q)
    (hr : k+r = q) : exp (-((q:ℝ)/h)*r)*mass κ h*unitMass^r ≤ mass τ h := by
  let e : κ ≃ Fin k := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hk])
  let f : τ ≃ Fin (k+r) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hq,hr])
  rw [mass_congr h e,mass_congr h f]
  refine le_trans ?_ (iter_step hh k r)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg unitMass_pos.le _)
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ _)
  rw [exp_le_exp,← hr,Nat.cast_add]
  field_simp
  linarith only [sq_nonneg (r:ℝ)]

end PachSelection.Orthant.HalfNormal
