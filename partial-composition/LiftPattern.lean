module

public import LiftRank

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open Finset
open scoped Classical
variable {I B : Type} [Fintype I] [Fintype B]

/-- All products of Euclidean row-norm bounds for finite factorizations. -/
def products (R : Matrix (Alice I B) (Bob I B) ℝ) : Set ℝ :=
  {p | ∃ n : ℕ, ∃ (U : Fin n → Alice I B → ℝ) (W : Fin n → Bob I B → ℝ),
    Factors R U W ∧ ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ (∀ x, ∑ t, (U t x)^2 ≤ A^2) ∧
      (∀ y, ∑ t, (W t y)^2 ≤ C^2) ∧ p = A*C}

def gamma₂ (R : Matrix (Alice I B) (Bob I B) ℝ) : ℝ := sInf (products R)

lemma finite_product (R : Matrix (Alice I B) (Bob I B) ℝ) : (products R).Nonempty := by
  obtain ⟨n,_,U,W,h,_,_⟩ := columns R
  have bound {X : Type} [Fintype X] (V : Fin n → X → ℝ) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ x, (∑ t, (V t x)^2) ≤ A^2 := by
    let p (x : X) := ∑ t, (V t x)^2
    have nn (x) : 0 ≤ p x := sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨Real.sqrt (∑ x, p x),Real.sqrt_nonneg _,fun x => ?_⟩
    rw [Real.sq_sqrt (sum_nonneg fun x _ => nn x)]
    exact single_le_sum (f:=p) (fun y _ => nn y) (mem_univ x)
  obtain ⟨A,pa,hu⟩ := bound U
  obtain ⟨C,pc,hw⟩ := bound W
  exact ⟨A*C,n,U,W,h,A,C,pa,pc,hu,hw,rfl⟩

/-- Proposition `lift`. The square root is k^(r/2). A single legal
    input suffices, and the argument works even for one address per block. -/
theorem pattern_lower {f : Promise (Cube I)} {α η : ℝ}
    (hη : 0 < η) (ha : η < α) (hf : ∃ z b, f z = some b) (k : 0 < Fintype.card B)
    {R : Matrix (Alice I B) (Bob I B) ℝ} (v : Valid f α R) :
    loss α η * Real.sqrt ((Fintype.card B:ℝ)^degreeAt f η) ≤ gamma₂ R ∧
    (loss α η)^2 * (Fintype.card B:ℝ)^degreeAt f η ≤ (R.rank:ℝ) := by
  refine ⟨le_csInf (finite_product R) ?_,rank_bound hη ha hf k v⟩
  rintro _ ⟨n,U,W,h,A,C,pa,pc,hu,hw,rfl⟩
  exact factor_bound hη ha hf k v h pa pc hu hw

end PartialComposition.Pattern
