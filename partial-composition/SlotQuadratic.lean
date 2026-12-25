module
public import SlotSign

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Unbounded
open scoped Classical
noncomputable section
variable {S G A : Type} [Fintype S] [Fintype G] [Fintype A]

/-- Squared deviations of the group weights from the singleton weight. -/
private def defect (y : Row G A) : ℝ :=
  ∑ i : G, ((∑ a : A, if y (i,a) then (1 : ℝ) else 0) - 1)^2

private theorem defect_dead {y : Row G A} (h : dead y) : 1 ≤ defect y := by
  obtain ⟨i,hi⟩ := h
  unfold defect
  refine le_trans ?_ (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i))
  simp [hi]

/-- A singleton slot annihilates the product; on all-broken inputs every
    factor is at least one. The sign separator needs two degrees per slot. -/
theorem quadratic_ceiling : sdeg (ordinary _) (gate S G A) ≤ 2 * Fintype.card S := by
  let D (x : Cube (S × G × A)) (s : S) := defect (atSlot x s)
  have quad (s : S) : Deg (ordinary _).coord 2 (fun x => D x s) := by
    unfold D defect atSlot
    apply Deg.sum
    intro i _
    have linear : Deg (ordinary (S × G × A)).coord 1
        (fun x => (∑ a : A, if x (s,i,a) then (1 : ℝ) else 0) - 1) := by
      apply Deg.sub _ (Deg.constant _)
      apply Deg.sum
      intro a _
      exact affine_bool (fun b => if b then 1 else 0) (s,i,a)
    exact linear.pow 2
  let coord (s : S) (z : S → ℝ) := z s
  have prodDeg := Deg.prod univ coord (fun s _ => Deg.var (x:=coord) s)
  rw [Nat.mul_comm]
  apply sdeg_le ((Deg.constant (1/2)).sub (prodDeg.subst D quad))
  intro x b h
  change 0 < sgn b * (1/2 - ∏ s : S, defect (atSlot x s))
  cases b with
  | false =>
    have lb : 1 ≤ ∏ s : S, defect (atSlot x s) :=
      one_le_prod₀ (fun s _ => defect_dead (gate_false.mp h s))
    norm_num [sgn]; linarith
  | true =>
    obtain ⟨s,a,hs,_⟩ := gate_true.mp h
    rw [prod_eq_zero (mem_univ s) (by rw [hs]; simp [defect,single])]
    norm_num [sgn]

#check quadratic_ceiling
#print axioms quadratic_ceiling
end
end PartialComposition.Secret.Linear.Slot
