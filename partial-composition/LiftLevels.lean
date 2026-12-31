module

public import LiftSpan
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open Metric
open scoped RealInnerProductSpace Classical
variable {X Y : Type} {n : ℕ}

abbrev Rows (X Y : Type) (n : ℕ) := X ⊕ Y → UnitRow n

def level (R : Matrix X Y ℝ) (n : ℕ) :=
  Prod.fst '' {v : ℝ × Rows X Y n | 0 ≤ v.1 ∧
    ∀ x y, R x y = v.1 * ⟪(v.2 (.inl x)).val,(v.2 (.inr y)).val⟫}

lemma level_closed [Fintype X] [Fintype Y] (R : Matrix X Y ℝ) (n : ℕ) :
    IsClosed (level R n) := by
  let K (x : X) (y : Y) := {v : ℝ × Rows X Y n |
    R x y = v.1 * ⟪(v.2 (.inl x)).val,(v.2 (.inr y)).val⟫}
  have h (x y) : IsClosed (K x y) := isClosed_eq continuous_const (by fun_prop)
  have closed : IsClosed ({v : ℝ × Rows X Y n | 0 ≤ v.1} ∩ ⋂ x, ⋂ y, K x y) :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_iInter fun x => isClosed_iInter (h x))
  unfold level
  apply isClosedMap_fst_of_compactSpace
  convert closed using 1
  ext v
  simp [K]

variable {I B : Type} [Fintype I] [Fintype B]
  {R : Matrix (Alice I B) (Bob I B) ℝ} {p : ℝ}

lemma product_level (hp : p ∈ products R) :
    ∃ d : Fin (Fintype.card (Alice I B ⊕ Bob I B) + 1), p ∈ level R d.val := by
  obtain ⟨m,U,W,eq,A,C,ha,hc,hu,hw,rfl⟩ := hp
  obtain ⟨u,lu⟩ := normalize_rows U ha hu
  obtain ⟨w,lw⟩ := normalize_rows W hc hw
  let v : Rows (Alice I B) (Bob I B) m := Sum.elim u w
  obtain ⟨d,z,gram⟩ := compress_rows v
  refine ⟨d,(A*C,z),⟨mul_nonneg ha hc,?_⟩,rfl⟩
  intro x y
  change R x y = A*C*⟪(z (.inl x)).val,(z (.inr y)).val⟫
  rw [gram]
  change R x y = A*C*⟪(u x).val,(w y).val⟫
  rw [mul_assoc,← real_inner_smul_right,← real_inner_smul_left,← lu,← lw,row_inner]
  exact eq x y

omit [Fintype I] [Fintype B] in
lemma level_product (hp : p ∈ level R n) : p ∈ products R := by
  obtain ⟨⟨q,v⟩,⟨hq,eq⟩,rfl⟩ := hp
  let U (x : Alice I B) := q • (v (.inl x)).val
  let W (y : Bob I B) := (v (.inr y)).val
  refine ⟨n,fun t x => U x t,fun t y => W y t,?_,q,1,hq,zero_le_one,?_,?_,(mul_one q).symm⟩
  · intro x y
    refine Eq.trans ?_ (row_inner (U x) (W y))
    exact (eq x y).trans (real_inner_smul_left _ _ _).symm
  · intro x
    rw [← EuclideanSpace.real_norm_sq_eq (U x)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    unfold U
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hq]
    exact mul_le_of_le_one_right hq (row_le _)
  · intro y
    rw [← EuclideanSpace.real_norm_sq_eq (W y)]
    exact pow_le_pow_left₀ (norm_nonneg _) (row_le (v (.inr y))) _

end PartialComposition.Pattern
