module

public import PivotBoxes
public import PivotRestore

/-! A single interpolation step in Theorem 32. Pivots are chosen on the
colour-box alphabets. The recursive table is independent of the test box. -/

@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.PivotSchedule
open Classical Finset Module

variable {I L F : Type} [Fintype I] [Field F] {X : I → Type} [∀ i, Fintype (X i)]
  {R : I → I → Prop} {label : ∀ i, X i → L} {C : ∀ i, Finset (X i)}

/-- `S` is the enlarged alphabet on each axis of its own colour class. -/
structure Plan (R : I → I → Prop) (label : ∀ i, X i → L) (C : ∀ i, Finset (X i))
    (V : ∀ i, Submodule F (↥(side R label C i) → F)) where
  piv : ∀ i, Finset (side R label C i)
  coeff : ∀ i, side R label C i → piv i → F
  safe : Admissible R (fun i (x : side R label C i) => label i x.val) piv
  size : (∑ i, (piv i).card) ≤ ∑ i, finrank F (V i)
  interpolate : ∀ i, ∀ x : side R label C i,
    x.val ∈ side R label (fun j => C j ∪ liftPivots piv j) i →
    ∀ f ∈ V i, f x = ∑ z, coeff i x z * f z

theorem plan_exists (symm : ∀ {i j}, R i j → R j i) (irr : ∀ i, ¬ R i i)
    (V : ∀ i, Submodule F (↥(side R label C i) → F)) : Nonempty (Plan R label C V) := by
  obtain ⟨P,c,safe,cost,interp⟩ := simultaneous R symm irr
    (fun i (x : side R label C i) => label i x.val) V
  exact ⟨⟨P, c, safe, cost, fun i x hx => interp i x ((side_iff P i x).mp hx)⟩⟩

private theorem restrict_correct {S N Y : I → Type}
    [∀ i, Fintype (S i)] [∀ i, Fintype (N i)]
    (a : ∀ i, N i → S i) (P : ∀ i, Finset (S i)) (c : ∀ i, S i → P i → F)
    (e : ∀ i, Y i → N i) (T : (∀ i, S i) → F) :
    act (fun i => correct (a i ∘ e i) (P i) (c i ∘ a i ∘ e i)) T =
      fun y => act (fun i => correct (a i) (P i) (c i ∘ a i)) T (fun i => e i (y i)) := by
  let L := fun i => correct (a i) (P i) (c i ∘ a i)
  let M := fun i => LinearMap.funLeft F F (e i)
  refine Eq.trans ?_ (act_funLeft e (act L T))
  change _ = ((act M).comp (act L)) T
  rw [act_comp]
  rfl

namespace Plan
variable {V : ∀ i, Submodule F (↥(side R label C i) → F)} (A : Plan R label C V)

def finalSide (i : I) := side R label (fun j => C j ∪ liftPivots A.piv j) i

def read (i : I) (x : A.finalSide i) : side R label C i :=
  ⟨x.val, mem_filter.mpr ⟨mem_univ _, fun j hj h z hz =>
    (mem_filter.mp x.property).2 j hj h z (mem_union_left _ hz)⟩⟩

def residual (T : (∀ i, X i) → F) : (∀ i, ↥(A.finalSide i)) → F :=
  act (fun i => correct (A.read i) (A.piv i) (A.coeff i ∘ A.read i))
    (fun x => T (fun i => (x i).val))

/-- Every admissible test of the residual admits a single admissible comparison
box, through which the correction factors and on which it kills all projected
high spaces. In particular no individual admissible box is chosen recursively. -/
theorem compare (symm : ∀ {i j}, R i j → R j i) (hc : Admissible R label C)
    (Y : ∀ i, Finset (X i)) (hy : Admissible R label Y) (inside : ∀ i, Y i ⊆ A.finalSide i) :
    let Z := fun i => C i ∪ liftPivots A.piv i ∪ Y i
    Admissible R label Z ∧ (∀ i, C i ⊆ Z i) ∧
    ∃ q : ∀ i, Z i → side R label C i, (∀ i z, (q i z).val = z.val) ∧
    ∃ M : ∀ i, (↥(Z i) → F) →ₗ[F] (↥(Y i) → F),
      (∀ i, (V i).map (LinearMap.funLeft F F (q i)) ≤ LinearMap.ker (M i)) ∧
      ∀ T : (∀ i, X i) → F, act M (fun z => T (fun i => (z i).val)) =
        fun y => A.residual T (fun i => ⟨(y i).val, inside i (y i).property⟩) := by
  intro Z
  have hz : Admissible R label Z := glued_box symm hc A.piv A.safe hy inside
  have inc (i : I) : C i ⊆ Z i := fun _ hx => mem_union_left _ (mem_union_left _ hx)
  let q (i : I) (z : Z i) : side R label C i := ⟨z.val, mem_filter.mpr ⟨mem_univ _,
    fun j hj h x hx => hz i z.val z.property j hj h x (inc j hx)⟩⟩
  let r (i : I) (y : Y i) : Z i := ⟨y.val, mem_union_right _ y.property⟩
  let p (i : I) (z : A.piv i) : Z i := ⟨z.val.val,
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ z.property))⟩
  let e (i : I) (y : Y i) : A.finalSide i := ⟨y.val, inside i y.property⟩
  let c (i : I) := A.coeff i ∘ q i ∘ r i
  refine ⟨hz, inc, q, fun _ _ => rfl, fun i => localCorrect (r i) (A.piv i) (p i) (c i), ?_, ?_⟩
  · intro i
    rintro _ ⟨f, hf, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext y
    exact sub_eq_zero.mpr (A.interpolate i (q i (r i y)) (inside i y.property) f hf)
  · intro T
    let U := fun x : ∀ i, ↥(side R label C i) => T (fun i => (x i).val)
    refine (correction_local q r A.piv p (fun _ _ => rfl) c U).trans ?_
    exact restrict_correct A.read A.piv A.coeff e U

/-- Add the interpolation slices, then restore the excluded labels. The
validity predicate may be arbitrary: only its restriction to the final sides
is needed from the recursive completion. -/
theorem complete [Nonempty I] (inj : ∀ i, Function.Injective (label i))
    {m Δ b : ℕ} (edges : (∑ j, #{i | R i j}) = 2 * m)
    (deg : ∀ j, #{i | R i j} ≤ Δ) (small : ∀ j, (C j).card ≤ b)
    (T : (∀ i, X i) → F) (valid : (∀ i, X i) → Prop)
    (U : (∀ i, ↥(A.finalSide i)) → F)
    (agree : ∀ y : ∀ i, ↥(A.finalSide i), valid (fun i => (y i).val) → U y = A.residual T y) :
    ∃ W : (∀ i, X i) → F, (∀ x, valid x → W x = T x) ∧
      Rect.rank W ≤ Rect.rank U + (2 * m * b + (Δ + 1) * ∑ i, (A.piv i).card) := by
  let D := (fun y : ∀ i, ↥(A.finalSide i) => T (fun i => (y i).val)) - A.residual T
  have hd : Rect.rank D ≤ ∑ i, (A.piv i).card :=
    correction_rank A.read A.piv (fun i => A.coeff i ∘ A.read i)
      (fun x => T (fun i => (x i).val))
  obtain ⟨W, hw, bound⟩ := restore A.finalSide T valid (U + D) (by
    intro y hy
    simp only [Pi.add_apply, D, Pi.sub_apply, agree y hy, add_sub_cancel])
  have cost := restoration_charge inj R C (liftPivots A.piv) edges deg small
  simp only [lift_card] at cost
  refine ⟨W, hw, bound.trans ?_⟩
  have h := (add_bound U D).trans (Nat.add_le_add_left hd (Rect.rank U))
  refine (Nat.add_le_add_right h _).trans ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left cost _

end Plan
#print axioms Plan.compare
#print axioms Plan.complete
#print axioms plan_exists
end SliceCore.TensorTransport.PivotSchedule
