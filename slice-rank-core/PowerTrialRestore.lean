module

public import PowerTrialStage
public import PowerSharedLift

/-! The member index selects the trial only on the partner side of a
slice. Thus restoration introduces no passive singleton directions. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive.Stage
open Classical Finset ListPack

variable {I J K L F : Type} [Fintype I] [Fintype J] [Field F]
  {X : I → Type} {Y : J → Type} [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
  {H : SimpleGraph I} {G : SimpleGraph J} {C : I → J → Prop}
  {a : ∀ i, X i → L} {b : ∀ j, Y j → L}
  {T : (∀ j, Y j) → (∀ i, X i) → F} {c : I → K}
  {s E h ε : ℝ} {cap : ℝ → ℕ}
  (draw : ∀ B, Stage H G C a b T c s E h ε cap B)

def pivotCount (i : Index J) := ∑ k, ((draw (before draw i)).plan.piv k).card

def restricted (r : ∀ j, Y j) (x : ∀ k, finalSide draw k) := T r (fun k => (x k).val)

theorem correction : Shared (restricted draw - residual draw) (∑ i, pivotCount draw i) := by
  let D (i : Index J) := restricted draw -
    (draw (before draw i)).output (sub draw i) (gone draw i)
  have cost (i : Index J) : Shared (D i) (pivotCount draw i) := by
    let t := draw (before draw i)
    let B := reference H C a b (surviving a (before draw i)) t.S t.Q
    have inc : ∀ k, finalSide draw k ⊆ B k := Interpolation.survivor_in (sub draw i) (gone draw i)
    exact Shared.correction (pick inc) t.plan.piv (fun k => t.plan.coeff k ∘ pick inc k)
      (fun r (x : ∀ k, B k) => T r (fun k => (x k).val))
  exact Shared.select D (assign draw) (pivotCount draw) cost

theorem restore {n : ℕ} (valid : (∀ j, Y j) → (∀ i, X i) → Prop)
    {U : (∀ j, Y j) → (∀ i, finalSide draw i) → F} (hu : Shared U n)
    (agree : ∀ r (y : ∀ i, finalSide draw i), valid r (fun i => (y i).val) →
      U r y = residual draw r y) :
    ∃ W : (∀ j, Y j) → (∀ i, X i) → F, (∀ r x, valid r x → W r x = T r x) ∧
      Shared W (n + (∑ k, pivotCount draw k) + ∑ i, (univ \ finalSide draw i).card) := by
  refine Shared.restore (finalSide draw) T valid (hu.add (correction draw)) ?_
  intro r y hy
  simp only [Pi.add_apply,Pi.sub_apply,agree r y hy,restricted]
  abel

theorem discarded (inj : ∀ i, Function.Injective (a i)) :
    (∑ i, (univ \ finalSide draw i).card) ≤ Fintype.card I * (finalMask draw).card := by
  have step (i : I) : (univ \ finalSide draw i).card ≤ (finalMask draw).card := by
    rw [← card_image_of_injective _ (inj i)]
    apply card_le_card
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    by_contra miss
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,miss⟩)
  simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum (s:=univ) (fun i _ => step i)

#print axioms correction
#print axioms restore
#print axioms discarded
end SliceCore.TensorTransport.Power.Passive.Stage
