module

public import PowerPrescribedQuadratic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! The power-objective specialization for the active induced graph. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Prescribed
open Classical Finset Passive

private theorem charge_power {u χ : ℝ} {k t : ℕ} (hu : 1 ≤ u)
    (hk : 0 < (k : ℝ)) (hc : 1 ≤ χ) :
    let s := 1+1/u
    let g := (t : ℝ)+1
    let d := (k : ℝ)+t
    let h := 1/(8*k : ℝ)
    let L := (u+1)*((k : ℝ)+1)^(1/u)/2
    let D := payment s
    let ε := colourTolerance s (χ*g)
    2*priceFactor k t u h ε ≤ 2*g*(k*d*(2*L*D*(k+1)*χ*g + ((k : ℝ)+1)^(s-1)) +
      ((k : ℝ)+1)*χ*h^(-s)) := by
  intro s g d h L D ε
  have hu' : 0 < u := by linarith
  have hg : 0 < g := by unfold g; positivity
  have hc' : 0 < χ := by linarith
  have hs : 1 < s := lt_add_of_pos_right _ (one_div_pos.mpr hu')
  have sp : 0 < s-1 := by linarith
  have hp : 0 < h := by unfold h; positivity
  have ht : ε = 1/(2*D*χ*g) := by
    unfold ε D colourTolerance payment
    field_simp
    ring
  have cap : capRate u ε k = 2*L*D*(k+1)*χ*g + ((k : ℝ)+1)^(s-1) := by
    have eq : s-1 = 1/u := add_sub_cancel_left _ _
    rw [capRate,ht,div_div_eq_mul_div,div_one,eq]
    unfold L
    ring
  have piv : pivotRate s h k ≤ χ*h^(-s) := by
    have kh : k*h ≤ χ := by
      have e : k*h = (1:ℝ)/8 := by unfold h; field_simp
      linarith
    rw [pivotRate,Real.rpow_sub hp,Real.rpow_one,div_div_eq_mul_div,
      Real.rpow_neg hp.le,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right kh (by positivity)
  unfold priceFactor roundPrice
  rw [cap,← mul_assoc (2 : ℝ),mul_assoc ((k : ℝ)+1) χ]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left piv (by positivity))) (by positivity)

variable {I L F : Type} {X : I → Type} [Field F] (A : Finset I)
  (T : (∀ i, X i) → F) (G : SimpleGraph I) (a : ∀ i, X i → L)
  [Fintype I] [∀ i, Fintype (X i)]

theorem theorem33_power (ha : A.Nonempty) (inj : ∀ i, Function.Injective (a i))
    {u : ℝ} (hu : 1 ≤ u) :
    let k := (A.card : ℝ)
    let t := (Fintype.card (PassiveAxis A) : ℝ)
    let χ := ((activeGraph A G).chromaticNumber.toNat : ℝ)
    let s := 1+1/u
    let g := t+1
    let d := k+t
    let h := 1/(8*k)
    let L := (u+1)*(k+1)^(1/u)/2
    let D := payment s
    let R := tau (passiveGraph A G) (passiveLabel A a) * maximumRank A T G a ha
    (completionRank A T G a ha : ℝ) ≤
      2*g*(k*d*(2*L*D*(k+1)*χ*g + (k+1)^(s-1)) + (k+1)*χ*h^(-s))*R := by
  intro k t χ s g d h L D R
  let : Nonempty ↥A := ha.to_subtype
  obtain ⟨c⟩ := (activeGraph A G).colorable_chromaticNumber_of_fintype
  let : Nonempty (Fin (activeGraph A G).chromaticNumber.toNat) := ⟨c (Classical.arbitrary ↥A)⟩
  have hc : 1 ≤ χ := Nat.one_le_cast.mpr (Nat.zero_lt_of_lt (c (Classical.arbitrary ↥A)).isLt)
  have hk : 0 < k := Nat.cast_pos.mpr (card_pos.mpr ha)
  have hg : 1 ≤ g := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hu' : 0 < u := by linarith
  have hs : 1 < s := lt_add_of_pos_right _ (one_div_pos.mpr hu')
  have hs' : s ≤ 2 := by unfold s; linarith only [(div_le_one hu').mpr hu]
  obtain ⟨he,he'⟩ := colour_range hs hs' (one_le_mul_of_one_le_of_one_le hc hg)
  have hp : 0 < h := by unfold h; positivity
  have cut : k*h ≤ 1/8 := le_of_eq (by unfold h; field_simp)
  have upper := completion_bound A T G a ha inj c (fun _ _ edge => c.valid edge)
    hu he he' hp (Or.inl cut) (by rw [Fintype.card_fin,Fintype.card_fin,Nat.cast_add,Nat.cast_one])
  exact upper.trans (mul_le_mul_of_nonneg_right (charge_power hu hk hc)
    (mul_nonneg (tau_nonneg _ _) (Nat.cast_nonneg _)))

#print axioms theorem33_power
end SliceCore.TensorTransport.Power.Prescribed
