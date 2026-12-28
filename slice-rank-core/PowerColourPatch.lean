module

public import PowerColour

/-! A bound for all enlarged boxes using the same high reference spaces,
chosen before the enlarged box or the output maps are given. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset Module TwoFlags PivotSchedule

variable {I K F : Type*} [Fintype I] [Nonempty I] [Fintype K] [Field F] {X : I → Type*}
  {s A : ℝ} {C Z D : ∀ i, Finset (X i)}

/-- The level spaces on the reference boxes. -/
def high (s : ℝ) (c : I → K) (C D : ∀ i, Finset (X i))
    (d : ∀ k i, Basis (↥(patch c C D k i)) F (↥(patch c C D k i) → F))
    (z : ∀ k i, patch c C D k i → ℝ) :=
  ownSpace c C D (fun k i => levelSpan F (d k i) (z k i) (threshold s (Fintype.card I)))

theorem patch_contraction {W : I → Type*} [∀ i, Fintype (W i)]
    (hs : 1 < s) (hs' : s ≤ 2) (c : I → K) (T : (∀ i, X i) → F)
    (d : ∀ k i, Basis (↥(patch c C D k i)) F (↥(patch c C D k i) → F))
    (z : ∀ k i, patch c C D k i → ℝ)
    (opt : ∀ k, Optimum s (fun _ => 1) (box T (patch c C D k)) (d k) (z k))
    (price : ∀ k, boxEnergy s T (patch c C D k) ≤ A)
    (core : (1-colourTolerance s (Fintype.card K))*A ≤ boxEnergy s T C)
    (upper : boxEnergy s T Z ≤ A) (inc : ∀ i, C i ⊆ Z i)
    (q : ∀ i, Z i → D i) (hq : ∀ i x, (q i x).val = x.val)
    (M : ∀ i, (↥(Z i) → F) →ₗ[F] (W i → F))
    (kill : ∀ i, (high s c C D d z i).map (LinearMap.funLeft F F (q i)) ≤ LinearMap.ker (M i)) :
    energy s (fun _ => 1) (fun _ : Unit => act M (box T Z ())) ≤ A/2 := by
  let Y := fun k i => ↥(patch c C Z k i)
  have sub (i : I) : Z i ⊆ D i := by
    intro x hx
    simpa only [hq] using (q i ⟨x,hx⟩).property
  let L := fun k i => LinearMap.funLeft F F (pick (patch_sub c inc k) i)
  let N := fun k i => LinearMap.funLeft F F (pick (patch_mono c C sub k) i)
  have common (k : K) (r : Unit) : act (L k) (box T Z r) = act (N k) (box T (patch c C D k) r) :=
    (patch_action T (patch_sub c inc k)).trans (patch_action T (patch_mono c C sub k)).symm
  have lower (k : K) : (1-colourTolerance s (Fintype.card K))*A ≤
      energy s (fun _ => 1) (fun r : Unit => act (L k) (box T Z r)) := by
    have eq : (fun r : Unit => act (L k) (box T Z r)) = box T (patch c C Z k) :=
      funext fun _ => patch_action T (patch_sub c inc k)
    rw [eq]
    exact core.trans (box_mono hs T (core_patch c inc k))
  have ref (k : K) : pathEnergy s (fun _ => 1) (z k) ≤ A := (opt k).energy_eq.symm.trans_le (price k)
  have : Nonempty K := Nonempty.map c inferInstance
  refine le_trans ?_ (half_cost hs (by positivity : 0 < (Fintype.card K : ℝ)) A).le
  exact unit_contraction (Y:=Y) (T:=box T Z) (D:=fun k => box T (patch c C D k))
    hs hs' upper (fun k => (opt k).cover) ref c (fun _ => id) L N common lower
    (fixed_projection F c inc) M id (fun i => patch_kernel c inc sub
      (fun k j => levelSpan F (d k j) (z k j) (threshold s (Fintype.card I))) q hq i (M i) (kill i))

#check patch_contraction
#print axioms patch_contraction
end SliceCore.TensorTransport.Power
