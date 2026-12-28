module

public import PartitionBias

/-! Analytic consequences use only ordinary rank truncation on the actual
smaller alphabet. No slack or list-preservation hypothesis is needed. -/
@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.RankCut
open Classical Finset Rect.Phase
open scoped ComplexOrder

variable {I E : Type} {V : I → Type} [Field E] [Fintype E] [Fintype I]
  [Nontrivial I] [∀ i, Fintype (V i)] {q s : ℕ} {C t : ℝ}

abbrev ordinaryRank (U : (∀ i, V i) → E) := rank MonomialCover.available U

def small (U : (∀ i, V i) → E) (S : ∀ i, Finset (V i)) (y : ∀ i, S i) : E :=
  U (fun i => y i)

variable {U : (∀ i, V i) → E} {S : ∀ i, Finset (V i)}
  (cut : min q (ordinaryRank (small U S)) = min q (ordinaryRank U)) (hc : 0 < C)

include cut hc in
theorem analytic (box : (ordinaryRank (small U S) : ℝ) ≤ C * analyticRank (small U S)) :
    min (q : ℝ) (analyticRank U) / C ≤ analyticRank (small U S) ∧
    analyticRank (small U S) ≤ analyticRank U := by
  have le : min q (ordinaryRank U) ≤ ordinaryRank (small U S) := by
    rw [← cut]
    exact min_le_right _ _
  refine ⟨(div_le_iff₀ hc).mpr ?_, analyticRank_onBox_le U S⟩
  rw [mul_comm]
  exact (min_le_min_left (q : ℝ) (analyticRank_le_partitionRank U)).trans
    (le_trans (by exact_mod_cast le) box)

include cut hc in
theorem decision (hq : q = ⌈C*t⌉₊)
    (full : (ordinaryRank U : ℝ) ≤ C * analyticRank U)
    (box : (ordinaryRank (small U S) : ℝ) ≤ C * analyticRank (small U S)) :
    (q ≤ ordinaryRank (small U S) ↔ q ≤ ordinaryRank U) ∧
    (analyticRank U < t → analyticRank (small U S) < t ∧ ordinaryRank (small U S) < q) ∧
    (C*t ≤ analyticRank U → t ≤ analyticRank (small U S) ∧ q ≤ ordinaryRank (small U S)) ∧
    ((ordinaryRank U : ℝ) < C * analyticRank U → analyticRank U ≤ t →
      ordinaryRank (small U S) < q) := by
  have cq : C*t ≤ q := by rw [hq]; exact Nat.le_ceil _
  have reject (lt : (ordinaryRank U : ℝ) < C*t) : ordinaryRank (small U S) < q := by
    have : ordinaryRank U < q := by exact_mod_cast lt.trans_le cq
    omega
  refine ⟨by omega, fun low => ⟨lt_of_le_of_lt (analyticRank_onBox_le U S) low,
    reject (full.trans_lt (mul_lt_mul_of_pos_left low hc))⟩, fun high => ⟨?_,?_⟩,
    fun strict low => reject (strict.trans_le (mul_le_mul_of_nonneg_left low hc.le))⟩
  · apply le_trans _ (analytic cut hc box).1
    rw [le_div_iff₀ hc, mul_comm]
    exact le_min cq high
  · have : q ≤ ordinaryRank U := by
      rw [hq, Nat.ceil_le]
      exact high.trans (analyticRank_le_partitionRank U)
    omega

include cut hc in
theorem floor_decision (ht : 0 < t) (hq : q = ⌊C*t⌋₊ + 1)
    (full : (ordinaryRank U : ℝ) ≤ C * analyticRank U) :
    (analyticRank U ≤ t → ordinaryRank (small U S) < q) ∧
    (C*t < analyticRank U → q ≤ ordinaryRank (small U S)) := by
  constructor
  · intro low
    have lt := (full.trans (mul_le_mul_of_nonneg_left low hc.le)).trans_lt (Nat.lt_floor_add_one (C*t))
    have : ordinaryRank U < ⌊C*t⌋₊ + 1 := by exact_mod_cast lt
    omega
  · intro high
    have lt := (Nat.floor_le (mul_pos hc ht).le).trans_lt (high.trans_le (analyticRank_le_partitionRank U))
    have : ⌊C*t⌋₊ < ordinaryRank U := by exact_mod_cast lt
    omega

/-- Scalar comparison on the restricted arrays suffices. In particular the
finite-field converse need not be assumed on every partition family. -/
theorem profile (B : Fin s → (∀ i, V i) → E) (S : ∀ i, Finset (V i)) (hc : 0 < C)
    (cuts : ∀ a, min q (ordinaryRank (small (combination B a) S)) =
      min q (ordinaryRank (combination B a)))
    (box : ∀ a, a ≠ 0 → (ordinaryRank (small (combination B a) S) : ℝ) ≤
      C * analyticRank (small (combination B a) S)) :
    let Q := (Fintype.card E : ℝ)
    let original := JointLaw.law (joint B)
    let projected := JointLaw.law (joint (onBox B S))
    univ.sup' univ_nonempty (fun y => |projected y - original y|) = projected 0 - original 0 ∧
    projected 0 - original 0 ≤ (Q ^ s)⁻¹ * ∑ a ∈ univ.erase (0 : Fin s → E),
        Q ^ (-↑(min q (ordinaryRank (combination B a))) / C) ∧
    ((∀ a, a ≠ 0 → q ≤ ordinaryRank (combination B a)) → ∀ y,
      |projected y - original y| ≤ (1-(Q^s)⁻¹)*Q^(-(q:ℝ)/C)) := by
  intro Q original projected
  have : Nontrivial (AddChar E ℂ) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [AddChar.card_eq]; exact Fintype.one_lt_card)
  obtain ⟨χ,hχ⟩ := exists_ne (1 : AddChar E ℂ)
  let P := fun a => ordinaryRank (combination B a)
  have hb (a : Fin s → E) (ha : a ≠ 0) :
      0 ≤ JointLaw.bias χ (joint B) a ∧
      JointLaw.bias χ (joint B) a ≤ JointLaw.bias χ (joint (onBox B S)) a ∧
      JointLaw.bias χ (joint (onBox B S)) a ≤ Complex.ofReal (Q^(-↑(min q (P a))/C)) := by
    rw [joint_bias, joint_bias]
    refine ⟨bias_nonneg χ _, ?_, ?_⟩
    · rw [bias_eq_rpow_analyticRank χ _ hχ, bias_eq_rpow_analyticRank χ _ hχ,
        Complex.real_le_real]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Fintype.card_pos (α := E))
        (neg_le_neg (analyticRank_onBox_le (combination B a) S))
    · rw [bias_eq_rpow_analyticRank χ _ hχ, Complex.real_le_real]
      refine Real.rpow_le_rpow_of_exponent_le ?_ ?_
      · exact_mod_cast Fintype.card_pos (α := E)
      rw [neg_div,neg_le_neg_iff,div_le_iff₀ hc,mul_comm]
      have le : min q (P a) ≤ ordinaryRank (small (combination B a) S) := by
        unfold P
        rw [← cuts a]
        exact min_le_right _ _
      exact (Nat.cast_le.mpr le).trans (box a ha)
  obtain ⟨peak,bound⟩ := JointLaw.rankProfile χ hχ (joint B) (joint (onBox B S)) q C P hb
  exact ⟨peak,bound,JointLaw.uniform χ hχ (joint B) (joint (onBox B S)) q C P hb⟩

#print axioms analytic
#print axioms decision
#print axioms floor_decision
#print axioms profile
end SliceCore.Block.Rectangular.RankCut
