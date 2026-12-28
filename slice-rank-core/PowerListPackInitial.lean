module

public import PowerListPackEnergy
public import PowerPassiveInitial

/-! The packed weighted objective of a compatible test has the same
initial upper bound as its active simultaneous objective. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive
open Classical Finset Module PivotSchedule ListPack

variable {I J F L : Type} [Fintype I] [Nonempty I] [Fintype J] [Field F]
  {X : I → Type} {Y : J → Type} [∀ j, Fintype (Y j)]
  (H : SimpleGraph I) (G : SimpleGraph J) (C : I → J → Prop)
  (a : ∀ i, X i → L) (b : ∀ j, Y j → L)
  {T : (∀ j, Y j) → (∀ i, X i) → F} {r : ℕ} {s : ℝ}
  {S : ∀ i, Finset (X i)} {Q : Finset (∀ j, Y j)}

/-- Even with a freely chosen list basis, we can always use the active
cover of the compatible sublist and put zero weight on the list axis. -/
theorem initial_weighted {α : ℝ} (hp : 1 < s) (hα : 0 < α) (hr : BoxBound H G C a b T r)
    (hs : Admissible H.Adj a S) (hv : ∀ p ∈ Q, Valid G.Adj b p)
    (hc : ∀ p ∈ Q, Compatible C a b S p) :
    weighted s α (subfamily T S Q) ≤ tau G b * (r : ℝ) :=
  (weighted_le_active hp hα _).trans (initial_energy H G C a b hp hr hs hv hc)

/-- With the paper's multiplier every weighted optimum, not only a
chosen clipped witness, has list weights strictly below one quarter. -/
theorem initial_optimum_quarter (hp : 1 < s) (hp' : s ≤ 2) (hr : BoxBound H G C a b T r)
    (hs : Admissible H.Adj a S) (hv : ∀ p ∈ Q, Valid G.Adj b p)
    (hc : ∀ p ∈ Q, Compatible C a b S p)
    {B : ∀ j, Basis (Axes Q (fun i => ↥(S i)) j) F (Axes Q (fun i => ↥(S i)) j → F)}
    {u : ∀ j, Axes Q (fun i => ↥(S i)) j → ℝ}
    (opt : Optimum s (multiplier (1/(16*(1+tau G b * (r : ℝ)))))
      (fun _ : Unit => pack (subfamily T S Q)) B u) (p : Q) :
    u none p < 1/4 := by
  have hR := mul_nonneg (tau_nonneg G b) (Nat.cast_nonneg (α := ℝ) r)
  refine list_weight_lt_quarter hp hp' hR opt.cover.1 ?_ p
  rw [← opt.energy_eq]
  exact initial_weighted H G C a b hp (by positivity) hr hs hv hc

#check initial_weighted
#print axioms initial_weighted
#check initial_optimum_quarter
#print axioms initial_optimum_quarter
end SliceCore.TensorTransport.Power.Passive
