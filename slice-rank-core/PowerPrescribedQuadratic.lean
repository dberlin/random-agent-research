module

public import PowerPrescribedComplete

/-! The printed quadratic bound, including the rounding and restoration costs. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Prescribed
open Classical Finset Passive

private theorem quadratic_price (k t : ℕ) (pos : 0 < (k : ℝ)) :
    let g := (t : ℝ)+1
    let d := (k : ℝ)+t
    2*priceFactor k t 1 (1/(4*k)) (1/(64*k*g)) =
      2*g*(k*d*(64*k*g*((k : ℝ)+1)^2 + ((k : ℝ)+1)) + 4*((k : ℝ)+1)*k^2) := by
  intro g d
  unfold priceFactor roundPrice pivotRate capRate d g
  simp only [div_one,add_sub_cancel_left,Real.rpow_one]
  field_simp
  ring

variable {I L F : Type} {X : I → Type} [Field F] (A : Finset I)
  (T : (∀ i, X i) → F) (G : SimpleGraph I) (a : ∀ i, X i → L)
  [Fintype I] [∀ i, Fintype (X i)]

theorem theorem33_quadratic (ha : A.Nonempty) (inj : ∀ i, Function.Injective (a i)) :
    let k := (A.card : ℝ)
    let t := (Fintype.card (PassiveAxis A) : ℝ)
    let g := t+1
    let d := k+t
    let R := tau (passiveGraph A G) (passiveLabel A a) * maximumRank A T G a ha
    (completionRank A T G a ha : ℝ) ≤ 2*g*(k*d*(64*k*g*(k+1)^2+k+1)+4*(k+1)*k^2)*R := by
  intro k t g d R
  let : Nonempty ↥A := ha.to_subtype
  have hk : 0 < k := Nat.cast_pos.mpr (card_pos.mpr ha)
  have hk' : 1 ≤ k := Nat.one_le_cast.mpr (card_pos.mpr ha)
  have hg : 1 ≤ g := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hkg := one_le_mul_of_one_le_of_one_le hk' hg
  have hg' : 0 < g := by linarith
  let ε := 1/(64*k*g)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε < 1 := (div_lt_one (by positivity : 0 < 64*k*g)).mpr (by nlinarith)
  have hh : 0 < 1/(4*k) := by positivity
  have cut : k*(1/(4*k)) ≤ 1/4 := le_of_eq (by field_simp)
  have tol : ε ≤ colourTolerance (1+1/1) (Fintype.card ↥A * (Fintype.card (Stage.Index (PassiveAxis A)) : ℝ)) := by
    rw [Fintype.card_coe,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    change 1/(64*k*g) ≤ colourTolerance (1+1/1) (k*g)
    unfold colourTolerance
    norm_num
    field_simp
    norm_num
  have bound := completion_bound A T G a ha inj (id : A → A)
    (fun _ _ edge => edge.ne) (le_refl (1 : ℝ)) he he' hh (Or.inr ⟨by norm_num,cut⟩) tol
  rw [quadratic_price _ _ hk] at bound
  simpa only [k,t,g,d,R,add_assoc] using bound

#print axioms theorem33_quadratic
end SliceCore.TensorTransport.Power.Prescribed
