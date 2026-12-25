module
public import WeightedAllFactors
public import WeightedSquares
public import WeightedOutput

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset Delay Rotation

variable {N : ℕ} {Ω : Type} {w : Fin N → ℕ} {W : ℝ}

/-- The tests specify only the margin. Both polynomial identities hold even
outside the cube, with the same reflection used for all evaluations. -/
theorem Difference.certify {t : Ω → Fin N → ℝ} {g : Promise Ω}
    (h : Difference t g (fun i => (w i : ℝ)) W) (pos : ∀ i, 0 < w i)
    (unit : ∀ x i, |t x i| ≤ 1) {B : ℝ} {T : ℕ} (le : W ≤ B)
    (hB : 0 < B) (hT : 0 < T) (time : 25*B ≤ T) :
    ∃ m : (Fin N → ℝ) → ℝ, Budget w (fun i z => z i) (T-1) m ∧
      Cone w (fun i z => z i) (T-1) (fun z => 1 - m z ^ 2) ∧
      ∀ x b, g x = some b → 3/5 ≤ sgn b * (2 * m (t x)^2 - 1) := by
  obtain ⟨I,inst,π,U,V,hu,hv,eq⟩ := scalarize h
  let r (i : I) := w (π i)
  let a (x : Ω) (i : I) := t x (π i)
  have hr (i) : 0 < r i := pos (π i)
  obtain ⟨A,iso,valid⟩ := tests r a g U V hB (fun x hx => (hu x hx).trans le)
    (fun y hy => (hv y hy).trans le) eq
  obtain ⟨hm,hc⟩ := square_certificate A π pos (fun i (z : Fin N → ℝ) => z i) hT iso
  refine ⟨_,hm,hc,?_⟩
  intro x b hx
  obtain ⟨v,eig,hv⟩ := valid x b hx
  exact output_margin A r hr (a x) iso (fun i => unit x (π i)) hB hT time b v eig hv

/-- A forced point constrains exactly the coordinates reaching their margins.
The sign convention is true for a positive coordinate. -/
def Forced (f : Promise (Cube (Fin N))) (γ t : Fin N → ℝ) (b : Bool) : Prop :=
  (∀ i, |t i| ≤ 1) ∧ ∀ z, (∀ i a, γ i ≤ sgn a * t i → z i = a) → f z = some b

private theorem reprice {t : Ω → Fin N → ℝ} {g : Promise Ω} {γ : Fin N → ℝ}
    (hg : ∀ i, 0 < γ i)
    (h : Difference (fun x i => t x i / (3*γ i)) g (fun i => (w i : ℝ) / γ i) W) :
    Difference t g (fun i => (w i : ℝ)) (W/3) := by
  obtain ⟨G,U,V,hu,hv,eq⟩ := h
  let c (i : Fin N) := (Real.sqrt (3*γ i))⁻¹
  have sq (i : Fin N) : c i ^ 2 = (3*γ i)⁻¹ := by
    unfold c; rw [inv_pow, Real.sq_sqrt (by have := hg i; positivity)]
  have price (u : ∀ i, (G i).E) : ∑ i, (w i : ℝ) * ‖c i • u i‖^2 =
      (∑ i, (w i : ℝ) / γ i * ‖u i‖^2) / 3 := by
    rw [Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq]
    have := (hg i).ne'
    field_simp
  refine ⟨G,fun x i => c i • U x i,fun y i => c i • V y i, ?_, ?_, ?_⟩
  · exact fun x hx => (price (U x)).trans_le (div_le_div_of_nonneg_right (hu x hx) (by norm_num))
  · exact fun y hy => (price (V y)).trans_le (div_le_div_of_nonneg_right (hv y hy) (by norm_num))
  · intro x hx y hy
    refine Eq.trans ?_ (eq x hx y hy)
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc (c i), ← pow_two, sq]
    rw [← sub_div, div_eq_mul_inv, mul_assoc]

/-- A fixed budget and a common cutoff suffice for *every* finite test list,
including an empty one and tests at either margin endpoint. -/
theorem HasWitness.finite_margins {f : Promise (Cube (Fin N))} {γ : Fin N → ℝ}
    (h : HasWitness (fun i => (w i : ℝ) / γ i) {x | f x = some false} {y | f y = some true} W)
    (pos : ∀ i, 0 < w i) (hg : ∀ i, 0 < γ i) (nn : 0 ≤ W) :
    ∃ D : ℕ, ((2*D : ℕ) : ℝ) ≤ 19300*W ∧
      ∀ (J : Type) [Fintype J] (t : J → Fin N → ℝ) (b : J → Bool),
      (∀ j, Forced f γ (t j) (b j)) →
      ∃ m : (Fin N → ℝ) → ℝ, Budget w (fun i z => z i) D m ∧
        Cone w (fun i z => z i) D (fun z => 1 - m z ^ 2) ∧
        ∀ j, 3/5 ≤ sgn (b j) * (2 * m (t j)^2 - 1) := by
  obtain ⟨B,T,le,hB,hT,time,cost⟩ := cutoff (show 0 ≤ 1158*W/3 by positivity)
  refine ⟨T-1,cost.trans_eq (by ring),?_⟩
  intro J inst t b hf
  let a (x : J) (i : Fin N) := t x i / (3*γ i)
  have hd : Difference a (fun x => some (b x)) (fun i => (w i : ℝ) / γ i) (1158*W) := by
    apply h.difference (fun i => div_nonneg (Nat.cast_nonneg _) (hg i).le) a _
      (by norm_num : (0:ℝ) ≤ 1158) (fun i => all_factors (fun x => a x i))
    intro x y hy z hz
    rw [← Option.some.inj hy]
    apply (hf x).2 z
    intro i v hv
    by_contra ne
    have hm : 1/3 ≤ sgn v * a x i := by
      unfold a; rw [← mul_div_assoc, le_div_iff₀ (by have := hg i; positivity)]; linarith
    exact hz (prod_eq_zero (mem_univ i) (forced hm ne))
  obtain ⟨m,hm,hc,hb⟩ := (reprice (t:=t) hg hd).certify pos (fun x => (hf x).1) le hB hT time
  exact ⟨m,hm,hc,fun j => hb j _ rfl⟩

#check Difference.certify
#print axioms Difference.certify
#check HasWitness.finite_margins
#print axioms HasWitness.finite_margins
end PartialComposition.Weighted
