module

public import WeightedReal
public import PackingOptimum

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset ProductLaw
open scoped Classical
variable {I : Type} {w : I → ℝ} {d : ℝ} {p : (I → ℝ) → ℝ}

def vertex (x : Cube I) (i : I) := bit i x

lemma Cost.nonneg (h : Cost w d p) (hw : ∀ i, 0 ≤ w i) : 0 ≤ d := by
  induction h with
  | const => exact le_rfl
  | var i => exact hw i
  | add _ _ ih _ => exact ih
  | mul _ _ ih jh => exact add_nonneg ih jh
  | mono _ le ih => exact ih.trans le

variable [Fintype I]

private lemma linear (i : I) : HasWeightedDeg w (w i) (fun x => vertex x i) := by
  intro S g
  have ne : ({i} : Finset I) ≠ S := by
    rintro rfl
    simp at g
  have one : (fun x : Cube I => vertex x i) = walsh {i} := by
    funext x
    simp only [vertex,walsh,prod_singleton]
  rw [one,walshCoeff,walsh_orthog,ite_eq_right ne]

/-- Restriction to signs charges every variable occurrence, including powers.
    No common denominator or positivity margin for the tariffs is needed. -/
theorem Cost.vertices (h : Cost w d p) (hw : ∀ i, 0 ≤ w i) :
    HasWeightedDeg w d (fun x => p (vertex x)) := by
  induction h with
  | const a => exact hasWeightedDeg_const le_rfl a
  | var i => exact linear i
  | add _ _ ih jh =>
    intro S g
    have l := ih S g
    have r := jh S g
    unfold walshCoeff at l r ⊢
    simp only [add_mul,unifAvg_add,l,r,zero_add]
  | mul _ _ ih jh => exact hasWeightedDeg_mul hw ih jh
  | mono _ le ih => exact fun S g => ih S (le.trans_lt g)

end PartialComposition.Weighted
