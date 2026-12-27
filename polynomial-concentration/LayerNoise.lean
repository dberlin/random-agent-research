module

public import LayerProduct
public import RationalFair
public import TransportSpectrum
public import StablePack

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge TransportPin
open scoped BigOperators RealInnerProductSpace

variable {I E : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cube I → E} {d m : ℕ} {h : ℝ}

omit [DecidableEq I] [Fintype I] in
theorem polySum {J : Type*} (A : Finset J) {s : Finset I} {f : J → Cube I → E}
    (hf : ∀ i ∈ A, Poly s d (f i)) : Poly s d (fun x => ∑ i ∈ A, f i x) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const _ _ _
  | insert i A hi ih =>
    simp only [sum_insert hi]
    exact .add (hf i (mem_insert_self ..)) (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem polyOfCoeff (hv : ∀ S, d < S.card → coeff F S = 0) : Poly univ d F := by
  have he : F = fun x => ∑ S, walsh S x • coeff F S := funext fun x => (RationalWalsh.inversion F x).symm
  rw [he]
  apply polySum
  intro S _
  rcases le_or_gt S.card d with h|h
  · exact .term _ (subset_univ _) h _
  simp only [hv _ h,smul_zero]; exact .const _ _ _

theorem allPoly (F : Cube I → E) : Poly univ (Fintype.card I) F :=
  polyOfCoeff fun S h => (h.not_ge (card_le_univ S)).elim

omit [DecidableEq I] [Fintype I] in
theorem asDegree {s : Finset I} (hf : Poly s d F) : RationalWalsh.Degree d F := by
  induction hf with
  | add _ _ ih ig => exact .add ih ig
  | term S _ hs a => exact (RationalWalsh.walsh_degree S hs).mulVec (.const 0 a)

omit [DecidableEq I] [Fintype I] in
theorem polyInner {s : Finset I} {G : Cube I → E} {q : ℕ} (hf : Poly s d F) (hg : Poly s q G) :
    RationalWalsh.Degree (d+q) (fun x => ⟪F x,G x⟫) := by
  classical
  induction hf with
  | add _ _ ih ig => simp only [inner_add_left]; exact .add ih ig
  | term S _ hs a =>
    induction hg with
    | add _ _ ih ig => simp only [inner_add_right]; exact .add ih ig
    | term T _ ht b =>
      refine .localize (S ∪ T) ((card_union_le ..).trans (Nat.add_le_add hs ht)) ?_
      intro x y he
      have e (A : Finset I) (ha : A ⊆ S ∪ T) : walsh A x = walsh A y :=
        prod_congr rfl fun i hi => by rw [he i (ha hi)]
      simp only [e S subset_union_left,e T subset_union_right]

def testBall (F : Cube I → E) (h : ℝ) (x : Cube I) := h^2 / (h^2 + ‖F x‖^2) - 1/2

theorem detectorCost (hf : Poly univ d F) (hh : 0 < h) :
    (∑ S, Real.sqrt S.card * ‖coeff (testBall F h) S‖^2) ≤ 2 * d := by
  let q (x : Cube I) := h^2 + ‖F x‖^2
  have hp (x) : 0 < q x := by unfold q; positivity
  have hq : RationalWalsh.Degree (d+d) q := by
    simp only [q, ← real_inner_self_eq_norm_sq]
    exact .add (.const _ _) (polyInner hf hf)
  have hg : RationalWalsh.Degree (d+d) (fun x => q x • testBall F h x) := by
    have he (x) : q x • testBall F h x = h^2 + (-(1/2:ℝ)) • q x := by
      change q x * (h^2/q x - 1/2) = h^2 + (-(1/2:ℝ))*q x
      rw [mul_sub, mul_div_cancel₀ _ (hp x).ne']; ring
    simp only [he]; exact .add (.const _ _) (hq.scale _)
  have hb (x) : ‖testBall F h x‖^2 ≤ 1/4 := by
    have hu : h^2 / q x ≤ 1 := (div_le_one (hp x)).mpr (le_add_of_nonneg_right (sq_nonneg _))
    have hl : 0 ≤ h^2 / q x := div_nonneg (sq_nonneg _) (hp x).le
    rw [Real.norm_eq_abs,sq_abs]
    change (h^2 / q x - 1/2)^2 ≤ 1/4
    nlinarith
  refine (RationalWalsh.fair_positive hq hp hg hb).trans ?_
  push_cast
  have hs : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) d)]

/-- Unconditional averaging is unchanged by resampling a fixed block. -/
theorem resample (H : Finset I) (f : Cube I → ℝ) : (𝔼 x, 𝔼 z, f (overwrite x H z)) = 𝔼 x, f x := by
  let swap (a : Cube I × Cube I) := (overwrite a.1 H a.2,overwrite a.2 H a.1)
  have hs : Function.Involutive swap := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ H <;> simp [swap,overwrite,hi]
  have he := Equiv.sum_comp (Function.Involutive.toPerm swap hs) (fun a => f a.1)
  change (∑ a : Cube I × Cube I, f (overwrite a.1 H a.2)) = _ at he
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div, he, sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,mul_div_cancel_left₀ _ (by positivity : (Fintype.card (Cube I):ℝ) ≠ 0)]

def variance (g : Cube I → ℝ) (U : Finset I) (x : Cube I) :=
  ∑ S : Finset I with S ≠ ∅, ‖conditional g U x S‖^2

theorem varianceAvg (g : Cube I → ℝ) (U : Finset I) :
    (𝔼 x, variance g U x) = ∑ S : Finset I with ¬Disjoint S U, ‖coeff g S‖^2 := by
  have he (S : Finset I) : (𝔼 x, ‖conditional g U x S‖^2) =
      ∑ T : Finset I with T \ Uᶜ = S, ‖coeff g T‖^2 := by
    simpa only [conditional_eq (allPoly g),SpectralThinning.energy,powerset_univ] using
      SpectralThinning.coeff_parseval univ (coeff g) Uᶜ S
  simp only [variance,expect_sum_comm,he]
  conv_lhs => arg 2; ext S; rw [sum_filter]
  rw [sum_comm,sum_filter]
  apply sum_congr rfl
  intro T _
  have e : T \ Uᶜ = T ∩ U := by ext; simp
  rw [sum_ite_eq, e]
  simp [disjoint_iff_inter_eq_empty]

omit [Fintype I] in
private theorem group_bound (U : Fin m → Finset I) (hm : 0 < m)
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (S : Finset I) :
    (((univ.filter fun i => ¬Disjoint S (U i)).card : ℝ) / m) ≤ Real.sqrt S.card / Real.sqrt m := by
  let A := univ.filter fun i => ¬Disjoint S (U i)
  have h₁ : (A.card:ℝ) ≤ m := Nat.cast_le.mpr (by simpa using card_le_univ A)
  have h₂ : (A.card:ℝ) ≤ S.card := Nat.cast_le.mpr (StablePack.hit_bound U hd S)
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),sq,sq,
    div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity : (0:ℝ) < m)).mpr
    (mul_le_mul h₂ h₁ (by positivity) (by positivity))) (by positivity)

theorem groupNoise (hf : Poly univ d F) (hh : 0 < h) (U : Fin m → Finset I) (hm : 0 < m)
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) :
    (𝔼 a, 𝔼 x, variance (testBall F h) (U a) x) ≤ 2 * d / Real.sqrt m := by
  simp only [varianceAvg,sum_filter,expect_sum_comm]
  refine le_trans ?_ (div_le_div_of_nonneg_right (detectorCost hf hh) (Real.sqrt_nonneg _))
  rw [sum_div]
  apply sum_le_sum
  intro S _
  rw [Fintype.expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,Fintype.card_fin,
    ← div_mul_eq_mul_div, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (group_bound U hm hd S) (sq_nonneg _)

end Layer
#print axioms Layer.groupNoise
