module

public import GuardSparse2Signs

@[expose] public section

/-! An explicit guard for rational sparse differences. The real parameters
witness simultaneous correctness; no entry of the table depends on their
values or on a choice of real projection. -/

namespace ThresholdCounting.ProjectionGuard.Sparse2
open Finset GuardPanel ThresholdCounting.Guard7 Polynomial
noncomputable section

variable {ι D : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
variable {L E : ι → D → ℚ} {d : ℕ} (θ : ι → ℚ)
    (H : SparseDiff (realRows L) (realRows E) d)

def fillQ (I : IndependentSet (realRows L)) (a : H.pin I → Bool) (j : ι)
    (u : scopeQ H I j → Bool) (k : D) : Bool :=
  if h : k ∈ H.pin I then a ⟨k,h⟩
  else if h' : k ∈ scopeQ H I j then u ⟨k,h'⟩ else false

def tableQ (I : IndependentSet (realRows L)) (a : H.pin I → Bool) (j : ι)
    (u : scopeQ H I j → Bool) : Bool := answerQ E θ I j (fillQ H I a j u)

private theorem local_answer (I : IndependentSet (realRows L)) (j : ι) (hj : j ∉ I.val)
    {x y : D → Bool} (hp : ∀ k ∈ H.pin I, x k = y k)
    (hs : ∀ k ∈ scopeQ H I j, x k = y k) :
    answerQ E θ I j x = answerQ E θ I j y := by
  unfold answerQ
  split
  next hw =>
    have he : differenceP E θ I j x = differenceP E θ I j y := by
      have hc := local_offset I j H θ 0 hj hw hp hs num (fun _ => true)
      change (∑ i : I.val, (solve L I.val (crossQ I j) i : ℝ) * off E θ x 0 i) - off E θ x 0 j =
        (∑ i : I.val, (solve L I.val (crossQ I j) i : ℝ) * off E θ y 0 i) - off E θ y 0 j at hc
      rw [← difference_eval, ← difference_eval, evalR_at_zero, evalR_at_zero] at hc
      ext n
      cases n with
      | zero => exact_mod_cast hc
      | succ n =>
        simp only [differenceP, rhoP, coeff_sub, finsetSum_coeff, coeff_C_mul,
          coeff_C, Nat.succ_ne_zero, ite_false]
    rw [he]
  next => rfl

theorem tableQ_val (I : IndependentSet (realRows L)) (x : D → Bool) (j : ι) (hj : j ∉ I.val) :
    tableQ θ H I (restrictBits (H.pin I) x) j (restrictBits (scopeQ H I j) x) =
      answerQ E θ I j x := by
  refine local_answer θ H I j hj ?_ ?_
  · intro k hk; simp [fillQ,hk,restrictBits]
  · intro k hk; by_cases h : k ∈ H.pin I <;> simp [fillQ,h,hk,restrictBits]

/-- Only the proof uses the real parameters. The output bits are the
coefficient signs, even for an impossible pin or an impossible local word. -/
def explicitGuard : SparseGuard (realRows L) (realRows E) (realVec θ) num (fun _ => true) d := by
  let t := Classical.choose (realize_signs E θ L)
  have ht := Classical.choose_spec (realize_signs E θ L)
  let T := Classical.choose ht
  have hp := (Classical.choose_spec ht).2.2
  let p := fun (I : IndependentSet (realRows L)) (x : D → Bool) =>
    Classical.choice (projection_exists I.property (off E θ x t) (centre exponent T))
  exact {
    pin := H.pin
    pin_card := H.pin_card
    base := centre exponent T
    param := t
    param_pos := (Classical.choose_spec ht).1
    proj := p
    offSet := fun I x => (hp I x (p I x)).2.2
    realized := (Classical.choose_spec ht).2.1
    orient := fun I x y i hi => ((hp I x (p I x)).1 ⟨i,hi⟩).trans
      ((hp I y (p I y)).1 ⟨i,hi⟩).symm
    scope := scopeQ H
    scope_card := fun I j => scopeQ_card I j H
    table := tableQ θ H
    table_eq := fun I x j hj => (tableQ_val θ H I x j hj).trans ((hp I x (p I x)).2.1 j hj).symm }

theorem explicitGuard_orientation (I : IndependentSet (realRows L)) (x : D → Bool) (i : ↥I.val) :
    ((explicitGuard θ H).proj I x).orientation i = orientationQ I i := by
  have hp := (Classical.choose_spec (Classical.choose_spec (realize_signs E θ L))).2.2
  exact (hp I x ((explicitGuard θ H).proj I x)).1 i

end
end ThresholdCounting.ProjectionGuard.Sparse2
