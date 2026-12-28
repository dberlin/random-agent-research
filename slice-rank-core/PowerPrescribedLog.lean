module

public import PowerPrescribedPower

/-! Optimization in Theorem 33. This bound also covers one active axis
and no passive axes: no division by the logarithm of the order. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Prescribed
open Classical Finset Passive

private theorem payment_le {u : ℝ} (hu : 1 ≤ u) : payment (1+1/u) ≤ 32*u := by
  have hp : 0 < u := by linarith
  have small : 1+1/u ≤ 2 := by linarith only [(div_le_one hp).mpr hu]
  have two : (2 : ℝ)^(1+1/u) ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) small).trans_eq (by norm_num)
  rw [payment,add_sub_cancel_left,div_le_iff₀ (by positivity)]
  calc
    _ ≤ 8*4 := by gcongr
    _ ≤ 32*(1+1/u) := by linarith [one_div_pos.mpr hp]
    _ = _ := by field_simp

set_option maxHeartbeats 800000 in
private theorem optimized {k t χ : ℝ} (hk : 1 ≤ k) (ht : 0 ≤ t) (hc : 0 ≤ χ) (hc' : χ ≤ k) :
    let u := max 1 (Real.log (k+1))
    let s := 1+1/u
    let g := t+1
    let d := k+t
    let h := 1/(8*k)
    let L := (u+1)*(k+1)^(1/u)/2
    let D := payment s
    2*g*(k*d*(2*L*D*(k+1)*χ*g + (k+1)^(s-1)) + (k+1)*χ*h^(-s)) ≤
      514*Real.exp 1*d^6*(1+Real.log d)^2 := by
  intro u s g d h L D
  have ku : 0 < k := by linarith
  have hd : 1 ≤ d := by unfold d; linarith
  have kd : k ≤ d := le_add_of_nonneg_right ht
  have gd : g ≤ d := by unfold g d; linarith
  have gp : 0 ≤ g := by unfold g; positivity
  have dp : 0 < d := by linarith
  have cd := hc'.trans kd
  have hu : 1 ≤ u := le_max_left _ _
  have up : 0 < u := by linarith
  have hs : 1 < s := lt_add_of_pos_right _ (one_div_pos.mpr up)
  have hi : s ≤ 2 := by unfold s; linarith only [(div_le_one up).mpr hu]
  have d2 : k+1 ≤ 2*d := by linarith
  have lu : u ≤ 1+Real.log d := by
    apply max_le
    · exact le_add_of_nonneg_right (Real.log_nonneg hd)
    · refine (Real.log_le_log (by positivity) d2).trans ?_
      rw [Real.log_mul (by norm_num) dp.ne']
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have root : (k+1)^(1/u) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < k+1),mul_one_div]
    exact Real.exp_le_exp.mpr ((div_le_iff₀ up).mpr (by rw [one_mul]; exact le_max_right _ _))
  have loss : L ≤ u*Real.exp 1 := by
    unfold L
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul (show u+1 ≤ u*2 by linarith) root (by positivity) (by positivity)).trans_eq ?_
    ring
  have hD : D ≤ 32*u := payment_le hu
  have pp : 0 < D := payment_pos hs
  have lp : 0 < L := by unfold L; positivity
  have hpos : 0 < h := by unfold h; positivity
  have first : 2*L*D*(k+1)*χ*g ≤ 128*Real.exp 1*u^2*d^3 := by
    calc
      _ ≤ 2*(u*Real.exp 1)*(32*u)*(2*d)*d*d := by gcongr
      _ = _ := by ring
  have more : 1 ≤ u^2*d^3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (one_le_pow₀ hd)
  have rnd : (k+1)^(s-1) ≤ Real.exp 1*u^2*d^3 := by
    rw [show s-1 = 1/u by unfold s; ring,mul_assoc]
    exact root.trans (le_mul_of_one_le_right (Real.exp_pos _).le more)
  have second : h^(-s) ≤ (8*d)^2 := by
    rw [Real.rpow_neg (by unfold h; positivity),show h = (8*k)⁻¹ from one_div _,
      Real.inv_rpow (by positivity),inv_inv]
    refine (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 8*k by linarith) hi).trans ?_
    norm_num
    gcongr
  have total : 2*L*D*(k+1)*χ*g + (k+1)^(s-1) ≤ 129*Real.exp 1*u^2*d^3 := by
    linarith only [first,rnd]
  have last : (k+1)*χ*h^(-s) ≤ 128*Real.exp 1*u^2*d^5 := by
    have ep : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    calc
      _ ≤ (2*d)*d*(8*d)^2 := by gcongr
      _ = 128*1*1*d^4 := by ring
      _ ≤ 128*1*1*d^5 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (by decide : 4 ≤ 5)) (by norm_num)
      _ ≤ _ := by gcongr; exact one_le_pow₀ hu
  calc
    _ ≤ 2*d*(d*d*(129*Real.exp 1*u^2*d^3) + 128*Real.exp 1*u^2*d^5) := by gcongr
    _ = 514*Real.exp 1*d^6*u^2 := by ring
    _ ≤ _ := by gcongr

variable {I L F : Type} {X : I → Type} [Field F] (A : Finset I)
  (T : (∀ i, X i) → F) (G : SimpleGraph I) (a : ∀ i, X i → L)
  [Fintype I] [∀ i, Fintype (X i)]

theorem theorem33 (ha : A.Nonempty) (inj : ∀ i, Function.Injective (a i)) :
    let d := (Fintype.card I : ℝ)
    let r := maximumRank A T G a ha
    let K := completionRank A T G a ha
    r ≤ K ∧ (K : ℝ) ≤ 514*Real.exp 1*d^6*(1+Real.log d)^2 *
      (tau (passiveGraph A G) (passiveLabel A a) * r) := by
  refine ⟨maximum_le_completion A T G a ha,?_⟩
  have colours := ENat.toNat_le_of_le_natCast (activeGraph A G).chromaticNumber_le_card
  rw [Fintype.card_coe] at colours
  have total : (A.card : ℝ) + (Fintype.card (PassiveAxis A) : ℝ) = Fintype.card I := by
    have cnt := Fintype.card_subtype_compl (fun i => i ∈ A)
    rw [Fintype.card_coe] at cnt
    rw [← Nat.cast_add]
    exact congrArg (Nat.cast : ℕ → ℝ) (show A.card + Fintype.card (PassiveAxis A) = Fintype.card I by
      rw [show Fintype.card (PassiveAxis A) = _ from cnt,Nat.add_sub_of_le (card_le_univ A)])
  refine (theorem33_power A T G a ha inj (le_max_left 1 (Real.log ((A.card : ℝ)+1)))).trans ?_
  have bound := optimized (Nat.one_le_cast.mpr (card_pos.mpr ha))
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (PassiveAxis A))) (Nat.cast_nonneg _)
    (Nat.cast_le.mpr colours)
  rw [← total]
  exact mul_le_mul_of_nonneg_right bound (mul_nonneg (tau_nonneg _ _) (Nat.cast_nonneg _))

#print axioms theorem33
end SliceCore.TensorTransport.Power.Prescribed
