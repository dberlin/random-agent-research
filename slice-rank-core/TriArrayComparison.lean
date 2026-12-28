module

public import TriArrayCurried
public import TriArrayFibre
public import TriMean
public import TriangleNested
public import RankCutAnalytic
public import DirectionBudget

/-! The sharp trilinear comparison for coefficient arrays and its consequences
on one nested sequence of boxes, chosen before the extension and mixture. -/
@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.RankCut
open Classical Finset Rect.Phase TensorTransport.Power.Karam

variable {F : Type} [Field F] {V : Fin 3 → Type} [∀ i, Fintype (V i)]
  {J : Type} [Fintype J] {q s : ℕ}

section Finite
variable [Fintype F] (U : (∀ i, V i) → F)

section Comparison
variable [∀ i, DecidableEq (V i)]

/-- Strict comparison for the coefficient definition of analytic rank. -/
theorem three_strict (hu : U ≠ 0) : (ordinaryRank U : ℝ) < 3 * analyticRank U := by
  have h := TriMean.strict_slice (A := V) (triCurried U) (triCurried_ne_zero U hu)
    (fun i => Pi.single i 1) (fun i => Pi.single i 1) (fun i => Pi.single i 1)
  have eq : (fun y : ∀ i, V i => triCurried U (Pi.single (y 0) 1)
      (Pi.single (y 1) 1) (Pi.single (y 2) 1)) = U := funext (triCurried_single U)
  rw [eq, ← analyticRank_curried U _ (triCurried_eval U)] at h
  have same : ordinaryRank U = Rect.rank U := partitionRank_eq U (by decide)
  rwa [same]

theorem three_zero (hu : U = 0) : ordinaryRank U = 0 ∧ analyticRank U = 0 := by
  subst U
  let Z := (0 : (∀ i, V i) → F)
  obtain ⟨D,_⟩ := Rect.feasible_zero V F (Fin.elim0 : Fin 0 → Fin 3)
  have same : ordinaryRank Z = Rect.rank Z := partitionRank_eq Z (by decide)
  refine ⟨same.trans (Nat.eq_zero_of_le_zero ((Rect.has_rank Z).2 0 ⟨D⟩)), ?_⟩
  rw [analyticRank, zeroProbability]
  simp only [eval, Pi.zero_apply, zero_mul, sum_const_zero, forall_const, ite_true,
    sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [div_self (by positivity), Real.log_one, neg_zero, zero_div]

theorem three_le : (ordinaryRank U : ℝ) ≤ 3 * analyticRank U := by
  by_cases h : U = 0
  · obtain ⟨hr,ha⟩ := three_zero U h
    simp [hr,ha]
  exact (three_strict U h).le

end Comparison

/-- The partition-rank decision rejects equality at the low endpoint,
including the zero array, without an external analytic comparison. -/
theorem three_test {S : ∀ i, Finset (V i)} {t : ℝ} (ht : 0 < t) (hq : q = ⌈3*t⌉₊)
    (cut : min q (ordinaryRank (small U S)) = min q (ordinaryRank U)) :
    (analyticRank U ≤ t → ordinaryRank (small U S) < q) ∧
    (3*t ≤ analyticRank U → q ≤ ordinaryRank (small U S)) ∧
    (analyticRank U < t → analyticRank (small U S) < t) ∧
    (3*t ≤ analyticRank U → t ≤ analyticRank (small U S)) := by
  have d := decision (U := U) (S := S) cut (by norm_num : (0:ℝ) < 3) hq
    (three_le U) (three_le (V := fun i => S i) (small U S))
  refine ⟨?_,fun h => (d.2.2.1 h).2,fun h => (d.2.1 h).1,fun h => (d.2.2.1 h).1⟩
  by_cases h : U = 0
  · intro _
    exact (d.2.1 (by rw [(three_zero U h).2]; exact ht)).2
  exact d.2.2.2 (three_strict U h)

/-- Maximum pointwise discrepancy and the high-rank estimate, expressed
with the same uniform input enumeration as the generic Fourier bound. -/
def Pointwise {I : Type} [Fintype I] [Nontrivial I] {X : I → Type}
    [∀ i, Fintype (X i)] (B : Fin s → (∀ i, X i) → F) (S : ∀ i, Finset (X i))
    (q : ℕ) (C : ℝ) : Prop :=
    let Q := (Fintype.card F : ℝ)
    let original := JointLaw.law (joint B)
    let projected := JointLaw.law (joint (onBox B S))
    univ.sup' univ_nonempty (fun y => |projected y - original y|) = projected 0 - original 0 ∧
    projected 0 - original 0 ≤ (Q ^ s)⁻¹ * ∑ a ∈ univ.erase (0 : Fin s → F),
        Q ^ (-↑(min q (ordinaryRank (combination B a))) / C) ∧
    ((∀ a, a ≠ 0 → q ≤ ordinaryRank (combination B a)) → ∀ y,
      |projected y - original y| ≤ (1-(Q^s)⁻¹)*Q^(-(q:ℝ)/C))

private theorem pointwise_of_cut {I : Type} [Fintype I] [Nontrivial I] {X : I → Type}
    [∀ i, Fintype (X i)] (B : Fin s → (∀ i, X i) → F) (S : ∀ i, Finset (X i))
    {C : ℝ} (hc : 0 < C)
    (cuts : ∀ a, min q (ordinaryRank (small (combination B a) S)) =
      min q (ordinaryRank (combination B a)))
    (box : ∀ a, a ≠ 0 → (ordinaryRank (small (combination B a) S) : ℝ) ≤
      C * analyticRank (small (combination B a) S)) : Pointwise B S q C :=
  profile B S hc cuts box

theorem three_profile (B : Fin s → (∀ i, V i) → F) (S : ∀ i, Finset (V i))
    (cuts : ∀ a, min q (ordinaryRank (small (combination B a) S)) =
      min q (ordinaryRank (combination B a))) : Pointwise B S q 3 := by
  apply pointwise_of_cut B S (by norm_num : (0:ℝ) < 3) cuts
  intro a _
  exact three_le (V := fun i => S i) (small (combination B a) S)
end Finite

/-- The order-three corollary simultaneously for all finite extension fields. -/
theorem three_nested (T : J → (∀ i, V i) → F) :
    ∃ S : ℕ → ∀ i, Finset (V i), Monotone S ∧ ∀ q,
      (∀ i, (S q i).card ≤ Fintype.card J * (q+1).choose 2) ∧
      ∀ (E : Type) [Field E] [Fintype E] (g : F →+* E) (a : J → E),
        let U := fun x => ∑ j, a j * g (T j x)
        let W := small U (S q)
        min q (ordinaryRank W) = min q (ordinaryRank U) ∧
        min (q : ℝ) (analyticRank U) / 3 ≤ analyticRank W ∧ analyticRank W ≤ analyticRank U := by
  obtain ⟨S,mono,hs⟩ := triangle_nested T (by decide)
  refine ⟨S,mono,fun q => ⟨(hs q).1,?_⟩⟩
  intro E _ _ g a U W
  have cut : min q (ordinaryRank W) = min q (ordinaryRank U) := (hs q).2 E g a
  exact ⟨cut, analytic (U := U) (S := S q) cut (by norm_num : (0:ℝ) < 3) (three_le (V := fun i => S q i) W)⟩

/-- The very same boxes give the analytic and joint bounds for all finite
extensions, including a family with no nonconstant output characters. -/
theorem three_joint (T : Fin s → (∀ i, V i) → F) :
    ∃ S : ℕ → ∀ i, Finset (V i), Monotone S ∧ ∀ q,
      (∀ i, (S q i).card ≤ s * (q+1).choose 2) ∧
      ∀ (E : Type) [Field E] [Fintype E] (g : F →+* E),
        let B := fun j x => g (T j x)
        Pointwise B (S q) q 3 ∧ ∀ a,
          let U := combination B a
          let W := small U (S q)
          min q (ordinaryRank W) = min q (ordinaryRank U) ∧
          min (q : ℝ) (analyticRank U) / 3 ≤ analyticRank W ∧ analyticRank W ≤ analyticRank U := by
  obtain ⟨S,mono,hs⟩ := three_nested T
  refine ⟨S,mono,fun q => ⟨by simpa using (hs q).1,?_⟩⟩
  intro E _ _ g B
  exact ⟨three_profile B (S q) (fun a => ((hs q).2 E g a).1), (hs q).2 E g⟩

#print axioms Pointwise
#print axioms three_joint
#print axioms three_strict
#print axioms three_zero
#print axioms three_le
#print axioms three_test
#print axioms three_profile
#print axioms three_nested
end SliceCore.Block.Rectangular.RankCut
