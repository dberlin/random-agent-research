module

public import MoveSelector

@[expose] public section
noncomputable section
namespace Move
open JumpCharge Finset MeasureTheory
open scoped BigOperators

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {d : ℕ} {P : (I → ℝ) → E}

/-- Ordinary vector-valued monomials allow repeated powers of the same coordinate.
The budget is total degree, not the number of distinct coordinates. -/
inductive TotalDegree (d : ℕ) : ((I → ℝ) → E) → Prop where
  | term (m : I → ℕ) (hm : ∑ i, m i ≤ d) (a : E) :
      TotalDegree d (fun x => (∏ i, x i ^ m i) • a)
  | add {u v : (I → ℝ) → E} (hu : TotalDegree d u) (hv : TotalDegree d v) :
      TotalDegree d (fun x => u x + v x)

omit [DecidableEq I] in
theorem TotalDegree.local (hp : TotalDegree d P) : RationalWalsh.Degree d P := by
  induction hp with
  | add _ _ ih jh => exact .add ih jh
  | term m hm a =>
    let S := univ.filter (fun i => m i ≠ 0)
    have hs : S.card ≤ d := by
      have h : S.card ≤ ∑ i ∈ S, m i := by
        simpa using sum_le_sum (s := S) (fun i hi => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hi).2)
      exact h.trans ((sum_le_sum_of_subset (subset_univ _)).trans hm)
    apply RationalWalsh.Degree.localize S hs
    intro x y he
    congr 1
    apply prod_congr rfl
    intro i _
    by_cases hi : m i = 0
    · simp [hi]
    rw [he i (mem_filter.mpr ⟨mem_univ _,hi⟩)]

omit [DecidableEq I] in
theorem TotalDegree.stronglyMeasurable (hp : TotalDegree d P) : StronglyMeasurable P := by
  induction hp with
  | add _ _ ih jh => exact ih.add jh
  | term m hm a =>
    have he : Continuous (fun x : I → ℝ => (∏ i, x i ^ m i) • a) :=
      (continuous_finsetProd _ fun i _ => (continuous_apply i).pow _).smul continuous_const
    exact he.stronglyMeasurable

theorem TotalDegree.selector (hp : TotalDegree d P) (b : (I → ℝ) × (I → ℝ)) :
    Poly univ d (fun z => P (choose b z)) := selector_poly hp.local b

end Move
#print axioms Move.TotalDegree.selector
#print axioms Move.TotalDegree.stronglyMeasurable
