module

public import TriArrayComparison

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.RankCut
open Classical Finset Rect.Phase

variable {I E : Type} [Fintype I] [Nontrivial I] [Field E] [Fintype E]
    {V : I → Type} [∀ i, Fintype (V i)] {q s : ℕ} {C : ℝ}

/-- The only external comparison required. It concerns full, nonzero
arrays over this finite field, not restricted tensors or a family of cuts. -/
def Converse (I E : Type) [Fintype I] [Nontrivial I] [Field E] [Fintype E] (C : ℝ) : Prop :=
  ∀ (X : I → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
    (U : (∀ i, X i) → E), U ≠ 0 → (ordinaryRank U : ℝ) ≤ C * analyticRank U

/-- Empty sides need no comparison input: they force the zero array. -/
theorem Converse.all (h : Converse I E C) [∀ i, DecidableEq (V i)]
    (U : (∀ i, V i) → E) : (ordinaryRank U : ℝ) ≤ C * analyticRank U := by
  by_cases hu : U = 0
  · subst U
    have hr : ordinaryRank (0 : (∀ i, V i) → E) ≤ 0 :=
      rank_le MonomialCover.available ⟨Fin.elim0,fun j => j.elim0,fun j => j.elim0,
        fun j => j.elim0,fun _ => by simp⟩
    rw [Nat.eq_zero_of_le_zero hr,analyticRank,zeroProbability]
    simp only [eval,Pi.zero_apply,zero_mul,sum_const_zero,forall_const,ite_true,
      sum_const,card_univ,nsmul_eq_mul,mul_one]
    rw [div_self (by positivity),Real.log_one,neg_zero,zero_div,mul_zero]
    exact Nat.cast_zero.le
  have live : Nonempty (∀ i, V i) := by
    by_contra empty
    exact hu (funext fun x => (empty ⟨x⟩).elim)
  let : ∀ i, Nonempty (V i) := fun i => ⟨Classical.choice live i⟩
  exact h V U hu

/-- Analytic and distribution conclusions at one threshold. Both rounding
rules use the same physical boxes. In particular the floor rule rejects
an analytic rank equal to the lower threshold. -/
def Guarantees (B : Fin s → (∀ i, V i) → E) (S : ∀ i, Finset (V i)) (q : ℕ) (C : ℝ) : Prop :=
  Pointwise B S q C ∧ ∀ a,
    let U := combination B a
    let W := small U S
    min q (ordinaryRank W) = min q (ordinaryRank U) ∧
    min (q : ℝ) (analyticRank U) / C ≤ min (q : ℝ) (analyticRank W) ∧
    analyticRank W ≤ analyticRank U ∧
    ∀ t : ℝ, 0 < t →
      (q = ⌈C*t⌉₊ →
        (q ≤ ordinaryRank W ↔ q ≤ ordinaryRank U) ∧
        (analyticRank U < t → analyticRank W < t ∧ ordinaryRank W < q) ∧
        (C*t ≤ analyticRank U → t ≤ analyticRank W ∧ q ≤ ordinaryRank W)) ∧
      (q = ⌊C*t⌋₊ + 1 →
        (analyticRank U ≤ t → ordinaryRank W < q) ∧
        (C*t < analyticRank U → q ≤ ordinaryRank W))

theorem guarantees (B : Fin s → (∀ i, V i) → E) (S : ∀ i, Finset (V i))
    (cuts : ∀ a, min q (ordinaryRank (small (combination B a) S)) =
      min q (ordinaryRank (combination B a)))
    (one : 1 ≤ C) (h : Converse I E C) : Guarantees B S q C := by
  have hc : 0 < C := zero_lt_one.trans_le one
  have box (a) := h.all (V:=fun i => S i) (small (combination B a) S)
  refine ⟨profile B S hc cuts (fun a _ => box a),fun a => ?_⟩
  intro U W
  have cut := cuts a
  have full := h.all U
  obtain ⟨lo,hi⟩ := analytic (U:=U) (S:=S) cut hc (box a)
  have cap : min (q : ℝ) (analyticRank U) / C ≤ q :=
    (div_le_iff₀ hc).mpr ((min_le_left _ _).trans (le_mul_of_one_le_right (by positivity) one))
  refine ⟨cut,le_min cap lo,hi,fun t ht => ⟨fun eq => ?_,fun eq => ?_⟩⟩
  · obtain ⟨test,reject,accept,_⟩ := decision (U:=U) (S:=S) cut hc eq full (box a)
    exact ⟨test,reject,accept⟩
  · exact floor_decision (U:=U) (S:=S) cut hc ht eq full

end SliceCore.Block.Rectangular.RankCut
