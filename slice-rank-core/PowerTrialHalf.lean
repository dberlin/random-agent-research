module

public import PowerTrialStage
public import PowerContractHalf

/-! The trial assignment is fixed globally. Partition a compatible test
by this assignment and charge each part against its own stage maximum. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive.Stage
open Classical Finset ListPack

variable {I J K L F : Type} [Fintype I] [Nonempty I] [Fintype J] [Field F]
  {X : I → Type} {Y : J → Type} [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
  {H : SimpleGraph I} {G : SimpleGraph J} {C : I → J → Prop}
  {a : ∀ i, X i → L} {b : ∀ j, Y j → L}
  {T : (∀ j, Y j) → (∀ i, X i) → F} {c : I → K}
  {s E h ε : ℝ} {cap : ℝ → ℕ}
  (draw : ∀ B, Stage H G C a b T c s E h ε cap B)

abbrev maximum (i : Index J) :=
  trialMaximum H G C a b T s (weight E) (surviving a (before draw i))

omit [Nonempty I] in
theorem maximum_le (i : Index J) : maximum draw i ≤
    trialMaximum H G C a b T s (weight E) (fun _ => univ) :=
  trial_max_mono fun _ => subset_univ _

variable [Fintype K] [Nonempty K]

theorem test_half (hs : 1 < s) (hs' : s ≤ 2) (hE : 0 ≤ E)
    (budget : trialMaximum H G C a b T s (weight E) (fun _ => univ) ≤ E)
    (proper : ∀ i j, H.Adj i j → c i ≠ c j)
    (hh : 0 < h) (cut : Fintype.card I*h ≤ 1/8 ∨ (s = 2 ∧ Fintype.card I*h ≤ 1/4))
    (tol : ε ≤ colourTolerance s (Fintype.card K * (Fintype.card (Index J) : ℝ)))
    {U : ∀ i, Finset (X i)} {R : Finset (∀ j, Y j)}
    (ok : Test H G C a b (finalSide draw) U R) :
    energy s (fun _ => 1) (fun r : ↥R => fun y : ∀ i, U i =>
      residual draw r.val (fun i => pick ok.inside i (y i))) ≤
      trialMaximum H G C a b T s (weight E) (fun _ => univ) / 2 := by
  let pickTrial := fun r : ↥R => assign draw r.val
  refine trial_contraction hs (by positivity : 0 < (Fintype.card K : ℝ)) _ pickTrial
    (maximum draw) (maximum_le draw) ?_
  intro i
  let P := R.filter fun r => assign draw r = i
  let member : {r : ↥R // pickTrial r = i} → ↥P := fun r =>
    ⟨r.val.val,mem_filter.mpr ⟨r.val.property,r.property⟩⟩
  have away (r : ∀ j, Y j) (hr : r ∈ P) :
      Disjoint (draw (before draw i)).used.active (tupleLabels b r) := by
    rw [← (mem_filter.mp hr).2]
    exact avoids draw r
  have price := (draw (before draw i)).class_bound hs hs' hE
    ((maximum_le draw i).trans budget) proper hh cut (sub draw i) (gone draw i)
    (ok.restrict (fun _ => Subset.rfl) (filter_subset _ R)) away member
  have same : part (fun r : ↥R => fun y : ∀ j, U j =>
        residual draw r.val (fun j => pick ok.inside j (y j))) pickTrial i =
      fun r => fun y : ∀ j, U j => (draw (before draw i)).output (sub draw i) (gone draw i)
        (member r).val (fun j => pick ok.inside j (y j)) := by
    funext r y
    have eq : assign draw r.val.val = i := r.property
    exact congrArg (fun k : Index J => (draw (before draw k)).output (sub draw k) (gone draw k)
      r.val.val (fun j => pick ok.inside j (y j))) eq
  rw [same]
  refine price.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tol ?_) ?_)
  · have sp : 0 < s-1 := by linarith
    unfold payment
    positivity
  · obtain ⟨S,Q,_,eq⟩ := trial_max_attained H G C a b T s (weight E) (surviving a (before draw i))
    rw [← eq]
    exact energy_nonneg hs (multiplier_pos (show 0 < weight E by unfold weight; positivity)) _
theorem residual_half (hs : 1 < s) (hs' : s ≤ 2) (hE : 0 ≤ E)
    (budget : trialMaximum H G C a b T s (weight E) (fun _ => univ) ≤ E)
    (proper : ∀ i j, H.Adj i j → c i ≠ c j)
    (hh : 0 < h) (cut : Fintype.card I*h ≤ 1/8 ∨ (s = 2 ∧ Fintype.card I*h ≤ 1/4))
    (tol : ε ≤ colourTolerance s (Fintype.card K * (Fintype.card (Index J) : ℝ))) :
    trialMaximum H G C (fun i (x : finalSide draw i) => a i x.val) b
      (residual draw) s (weight E) (fun _ => univ) ≤
      trialMaximum H G C a b T s (weight E) (fun _ => univ) / 2 := by
  obtain ⟨U,R,ok,eq⟩ := trial_max_attained H G C
    (fun i (x : finalSide draw i) => a i x.val) b (residual draw) s (weight E) (fun _ => univ)
  have flat : Test H G C a b (finalSide draw) (flatten U) R := by
    refine ⟨flatten_sub U,flatten_admissible U ok.good,ok.eligible,?_⟩
    intro r hr i j edge x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact ok.compatible r hr i j edge y hy
  let f := fun i (x : U i) => (⟨x.val.val,mem_image.mpr ⟨x.val,x.property,rfl⟩⟩ : flatten U i)
  have hp : 0 < weight E := by unfold weight; positivity
  refine eq.symm.trans_le ((weighted_le_active hs hp _).trans ?_)
  exact (energy_restrict_le hs (fun _ => zero_lt_one) f id
    (fun r : ↥R => fun y : ∀ i, flatten U i => residual draw r.val
      (fun i => pick flat.inside i (y i)))).trans
      (test_half draw hs hs' hE budget proper hh cut tol flat)

#print axioms maximum_le
#print axioms test_half
#print axioms residual_half
end SliceCore.TensorTransport.Power.Passive.Stage
