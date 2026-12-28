module

public import PowerTrialIteration
public import PowerPrescribedBox

/-! Transfer a single shared completion to the original axes. Both
rank extrema refer to the prescribed active singletons on those axes. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Prescribed
open Classical Finset Passive

variable {I L F : Type} {X : I → Type} [Field F] (A : Finset I)
  (T : (∀ i, X i) → F) (G : SimpleGraph I) (a : ∀ i, X i → L)

theorem valid_parts {x : ∀ i, X i} (ok : Valid G.Adj a x) :
    jointlyValid (activeGraph A G) (passiveGraph A G) (edge A G)
      (activeLabel A a) (passiveLabel A a) (fun i => x i.val) (fun i => x i.val) :=
  ⟨fun i j => ok i.val j.val,fun i j => ok i.val j.val,fun i j => ok i.val j.val⟩

variable [Fintype I] [∀ i, Fintype (X i)]

theorem completion_bound (ha : A.Nonempty) (inj : ∀ i, Function.Injective (a i))
    {K : Type} [Fintype K] [Nonempty K] (c : A → K)
    (proper : ∀ i j, (activeGraph A G).Adj i j → c i ≠ c j)
    {u h ε : ℝ} (hu : 1 ≤ u) (he : 0 < ε) (he' : ε < 1) (hh : 0 < h)
    (cut : (A.card : ℝ)*h ≤ 1/8 ∨ (1+1/u = 2 ∧ (A.card : ℝ)*h ≤ 1/4))
    (tol : ε ≤ colourTolerance (1+1/u) (Fintype.card K * (Fintype.card (Stage.Index (PassiveAxis A)) : ℝ))) :
    (completionRank A T G a ha : ℝ) ≤
      2*priceFactor A.card (Fintype.card (PassiveAxis A)) u h ε *
        (tau (passiveGraph A G) (passiveLabel A a) * maximumRank A T G a ha) := by
  let : Nonempty ↥A := ha.to_subtype
  obtain ⟨W,m,good,shared,bound⟩ := Passive.complete (activeGraph A G) (passiveGraph A G)
    (edge A G) (activeLabel A a) (passiveLabel A a) (fun i => inj i.val) c proper hu he he' hh
    (by simpa only [Fintype.card_coe] using cut) tol (box_bound A T G a ha)
  let V (x : ∀ i, X i) := W (fun i => x i.val) (fun i => x i.val)
  have eq : curry A V = W := by
    funext p y
    simp only [curry,V,join_active,join_passive]
  have agrees (x : ∀ i, X i) (ok : Valid G.Adj a x) : V x = T x := by
    simpa only [curry,join_parts] using good _ _ (valid_parts A G a ok)
  have rankBound := rank_le A V ha ((admits_iff_shared A V m).mpr (eq.symm ▸ shared))
  have comparison := ((least A T G a ha).2 ⟨V,agrees,rfl⟩).trans rankBound
  rw [Fintype.card_coe] at bound
  exact (Nat.cast_le.mpr comparison).trans bound

#print axioms valid_parts
#print axioms completion_bound
end SliceCore.TensorTransport.Power.Prescribed
