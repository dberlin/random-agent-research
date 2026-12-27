module

public import RankFiniteUndo
public import RankTransfer

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical GraphWitness Release Finset

universe v u w

def finitePlan (A : ℕ → ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,1)
  | m+1, d =>
    let r := finitePlan A m (d+1)
    let K := r.2 * liftLoss A d + 1
    (max r.1 (fieldSize (d-1) (accuracy A d K)), 2 * (diagonalLoss (d-1) * K))

def finiteLoss (A : ℕ → ℕ) (d : ℕ) :=
  ∑ m ∈ range (d*d+1), ((finitePlan A m d).1 + 1) * (finitePlan A m d).2

variable {I : Type v} {X E : Type*} {A : ℕ → ℕ} [Fintype I] [Nontrivial I] [Fintype X] [Fintype E]

theorem large_field {F : Type u} [Field F] [Fintype F] (analytic : Analytic.{u} A X)
    (stable : ∀ (J : Type v) [Fintype J], Stability.{u} A J X)
    (l r : E → I) (ne : ∀ e, l e ≠ r e) (m : ℕ) (edges : Fintype.card E = m)
    (size : (finitePlan A m (Fintype.card I)).1 ≤ Fintype.card F)
    (T : (I → X) → F) (n : ℕ) (h : BoxBound l r T n) :
    Completes l r T ((finitePlan A m (Fintype.card I)).2*n) := by
  induction m generalizing E I n with
  | zero =>
    have empty := Fintype.card_eq_zero_iff.mp edges
    simpa only [finitePlan,one_mul] using h.noEdges
  | succ m ih =>
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card E by omega)
    let d := Fintype.card I
    let r0 := finitePlan A m (d+1)
    let K := r0.2 * liftLoss A d + 1
    have hk : 0 < K := Nat.succ_pos _
    have hs : max r0.1 (fieldSize (d-1) (accuracy A d K)) ≤ Fintype.card F := size
    apply absorb l r (diagonalLoss (d-1)*K) _ h
    intro V s pos box
    have lift := finite_lift (stable (Option I)) e (ne e) box
    have count : Fintype.card (Other e) = m := by rw [card_other,edges]; omega
    have sz : (finitePlan A m (Fintype.card (Option I))).1 ≤ Fintype.card F := by
      rw [Fintype.card_option]; exact (le_max_left _ _).trans hs
    have comp := ih (reduced l e) (reduced r e) (fun j he => ne j.val (Option.some.inj he))
      count sz _ _ lift
    rw [Fintype.card_option,← mul_assoc] at comp
    exact finite_undo analytic e (ne e) hk pos ((le_max_right _ _).trans hs)
      (comp.mono (Nat.mul_le_mul_right _ (Nat.le_succ _)))

theorem finite_comparison {F : Type u} [Field F] [Finite F] (analytic : Analytic.{0} A X)
    (stable : ∀ (J : Type v) [Fintype J], Stability.{0} A J X)
    (l r : E → I) (ne : ∀ e, l e ≠ r e) (inj : Function.Injective (fun e => (l e,r e)))
    (T : (I → X) → F) (n : ℕ) (h : BoxBound l r T n) :
    Completes l r T (finiteLoss A (Fintype.card I) * n) := by
  let d := Fintype.card I
  let p := finitePlan A (Fintype.card E) d
  have card : Fintype.card E ≤ d*d := (Fintype.card_le_of_injective _ inj).trans_eq (Fintype.card_prod _ _)
  have le : (p.1 + 1)*p.2 ≤ finiteLoss A d := single_le_sum
    (f := fun m => ((finitePlan A m d).1+1)*(finitePlan A m d).2) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le card))
  apply Completes.mono _ (Nat.mul_le_mul_right n le)
  apply enlarge_once p.1 p.2 _ T n h
  intro K _ fin sz U s box
  let := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at sz
  exact large_field analytic stable l r ne _ rfl sz U s box

/-- Karam's comparison for all fields, with the same coefficient for every
field, graph and label set. The only external inputs concern full tensors. -/
theorem karam {F : Type u} [Field F] (analytic : Analytic.{0} A X)
    (stable : ∀ (J : Type v) [Fintype J], Stability.{0} A J X)
    (l r : E → I) (ne : ∀ e, l e ≠ r e) (inj : Function.Injective (fun e => (l e,r e)))
    (T : (I → X) → F) :
    disjoint l r T ≤ essential l r T ∧ essential l r T ≤
      max (linearLoss (Fintype.card I)) (finiteLoss A (Fintype.card I)) * disjoint l r T := by
  refine ⟨disjoint_le_essential l r T,?_⟩
  rcases finite_or_infinite F with hf|hi
  · exact (finite_comparison analytic stable l r ne inj T _ (disjoint_spec l r T)).bound.trans
      (Nat.mul_le_mul_right _ (le_max_right _ _))
  · exact (karam_infinite l r ne inj T).2.trans (Nat.mul_le_mul_right _ (le_max_left _ _))

def transferLoss (A : ℕ → ℕ) (d : ℕ) := finiteLoss A d * ((d-1) * A d) + 1

/-- A single draw works for all extension evaluations, including finite
extension fields. The finite completion theorem is discharged internally. -/
theorem sampling {F σ : Type*} [Field F] [Fintype σ] (analytic : Analytic.{0} A X)
    (stable : ∀ (J : Type v) [Fintype J], Stability.{0} A J X) (extension : Stability.{w} A I X)
    (l r : E → I) (ne : ∀ e, l e ≠ r e) (inj : Function.Injective (fun e => (l e,r e)))
    (T : (I → X) → MvPolynomial σ F) (b : ℕ) (degree : ∀ x, (T x).totalDegree ≤ b)
    (H : ℝ) (hH : (transferLoss A (Fintype.card I):ℝ) * cutoff b (Fintype.card I) *
      ((Fintype.card σ:ℝ)+1) ≤ H) :
    Coins.Rare (AllFailure.{w} l r T H (fraction b (Fintype.card I) / transferLoss A (Fintype.card I)))
      (Real.exp (-(fraction b (Fintype.card I) / transferLoss A (Fintype.card I) * H))) :=
  transfer extension l r ne inj (finiteLoss A (Fintype.card I))
    (fun _ _ _ => finite_comparison analytic stable l r ne inj) T b degree _ (Nat.succ_pos _)
    (Nat.le_succ _) H hH

end PartitionRank
end
