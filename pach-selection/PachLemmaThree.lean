module

public import PachWitnessVolume

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness
open MeasureTheory Real Finset
variable {d : ℕ}
local notation "ι" => Fin d

lemma root_le {x y : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y^d) :
    x^(1/(d:ℝ)) ≤ y := by
  rw [one_div]
  exact (Real.rpow_le_rpow hx h (by positivity : 0 ≤ (d:ℝ)⁻¹)).trans_eq
    (pow_rpow_inv_natCast hy hd.ne')

/-- Lemma 3. The support hypotheses are written pointwise, equivalently
to the maxima on the respective compact bodies. -/
theorem lemma3 (hd : 0 < d) {E : ι → Set (V d)} (hc : ∀ i, IsCompact (E i))
    (hv : ∀ i, Convex ℝ (E i)) (h : Admissible E) :
    (∏ i, volume.real (E i))^(1/(d:ℝ)) ≤ 2^d/(d.factorial:ℝ) :=
  root_le hd (prod_nonneg fun _ _ => measureReal_nonneg) (by positivity) (volume_product hc hv h)

def unitDiamond (d : ℕ) := {x : V d | ∑ i, |x i| ≤ 1}

lemma unitDiamond_volume (d : ℕ) : volume.real (unitDiamond d) = 2^d/(d.factorial:ℝ) := by
  let v : V d := WithLp.toLp 2 fun _ => 1
  have h : unitDiamond d = weightedDiamond v 1 := by ext; simp [unitDiamond,weightedDiamond,v]
  rw [h,weighted_volume (fun _ => zero_lt_one) zero_lt_one]
  simp [v]

lemma unitDiamond_convex (d : ℕ) : Convex ℝ (unitDiamond d) := by
  intro x hx y hy a b ha hb hab
  change ∑ i, |(a • x + b • y) i| ≤ 1
  calc
    _ ≤ ∑ i, (a*|x i|+b*|y i|) := by
      apply sum_le_sum
      intro i _
      simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ha,
        abs_of_nonneg hb] using abs_add_le (a*x i) (b*y i)
    _ ≤ a+b := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      exact add_le_add (mul_le_of_le_one_right ha hx) (mul_le_of_le_one_right hb hy)
    _ = 1 := hab

lemma unitDiamond_compact (d : ℕ) : IsCompact (unitDiamond d) := by
  have hc : IsClosed (unitDiamond d) := isClosed_le (by fun_prop) continuous_const
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toHomeomorph
  apply (e.isClosedEmbedding.isCompact_preimage (isCompact_Icc (a := fun _ => (-1:ℝ))
    (b := fun _ => 1))).of_isClosed_subset hc
  intro x hx
  have h (i : Fin d) := abs_le.mp ((single_le_sum (f := fun j => |x j|)
    (fun _ _ => abs_nonneg _) (mem_univ i)).trans (show ∑ j, |x j| ≤ 1 from hx))
  exact ⟨fun i => (h i).1,fun i => (h i).2⟩

/-- The sum-norm balls admit all signed unit-corner witnesses and attain
exact equality. This direction requires no uniqueness assertion. -/
theorem lemma3_equality (hd : 0 < d) :
    Admissible (fun _ : ι => unitDiamond d) ∧
      (∏ _i : ι, volume.real (unitDiamond d))^(1/(d:ℝ)) = 2^d/(d.factorial:ℝ) := by
  constructor
  · intro s
    let v : V d := WithLp.toLp 2 fun i => if s i then (1:ℝ) else -1
    have hv (i : ι) : |v i| = 1 := by cases h : s i <;> simp [v,h]
    refine ⟨v,fun i => ?_,?_⟩
    · cases h : s i <;> simp [v,h]
    · intro i x hx
      rw [real_inner,hv]
      refine le_trans (sum_le_sum fun j _ => ?_) (show ∑ j, |x j| ≤ 1 from hx)
      exact (le_abs_self _).trans_eq (by rw [abs_mul,hv,one_mul])
  · rw [prod_const,card_univ,Fintype.card_fin,one_div,pow_rpow_inv_natCast measureReal_nonneg hd.ne',
      unitDiamond_volume]

end PachSelection.OrthantWitness
