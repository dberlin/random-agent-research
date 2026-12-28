module

public import PowerListGapFamily
public import PowerColour

/-! Comparison of genuine tests: keep the enlarged active sides of one
colour, the core elsewhere, and the core list. The output family can
use any members of the enlarged list, including those outside the core. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.ListPack
open Classical Finset Module TwoFlags

universe u
variable {I K F P : Type*} [Fintype I] [Field F] {X : I → Type u} {R : Type u}
  {s α A E h ε : ℝ} {C D Z : ∀ i, Finset (X i)} {Q H : Finset R}

/-- Both the active sides and the list can be restricted. -/
theorem weighted_mono (hs : 1 < s) (hα : 0 < α) (T : R → (∀ i, X i) → F)
    (inc : ∀ i, C i ⊆ Z i) (sub : Q ⊆ H) :
    weighted s α (subfamily T C Q) ≤ weighted s α (subfamily T Z H) := by
  let f : ∀ j, Axes Q (fun i => ↥(C i)) j → Axes H (fun i => ↥(Z i)) j
    | none => fun r => ⟨r.val,sub r.property⟩
    | some i => pick inc i
  exact energy_restrict_le hs (multiplier_pos hα) f id (fun _ : Unit => pack (subfamily T Z H))

abbrev refAxes (c : I → K) (C D : ∀ i, Finset (X i)) (Q : Finset R) (k : K) :=
  Axes Q (fun i => ↥(patch c C D k i))

variable [Nonempty I] [Fintype K]

/-- The high spaces come only from reference optima, independent of
`Z`, `H`, the output maps and the choice of output list members. -/
theorem patch_gap {W : I → Type*} [∀ i, Fintype (W i)]
    (hs : 1 < s) (hs' : s ≤ 2) (hE : 0 ≤ E) (budget : A ≤ E)
    (c : I → K) (T : R → (∀ i, X i) → F)
    (d : ∀ k j, Basis (refAxes c C D Q k j) F (refAxes c C D Q k j → F))
    (z : ∀ k j, refAxes c C D Q k j → ℝ)
    (opt : ∀ k, Optimum s (multiplier (1/(16*(1+E))))
      (fun _ : Unit => pack (subfamily T (patch c C D k) Q)) (d k) (z k))
    (price : ∀ k, weighted s (1/(16*(1+E))) (subfamily T (patch c C D k) Q) ≤ A)
    (core : (1-ε)*A ≤ weighted s (1/(16*(1+E))) (subfamily T C Q))
    (upper : weighted s (1/(16*(1+E))) (subfamily T Z H) ≤ A)
    (inc : ∀ i, C i ⊆ Z i) (list : Q ⊆ H)
    (q : ∀ i, Z i → D i) (hq : ∀ i x, (q i x).val = x.val)
    (M : ∀ i, (↥(Z i) → F) →ₗ[F] (W i → F)) (g : P → H)
    (hh : 0 < h) (cap : Fintype.card I*h ≤ 1/8 ∨ (s = 2 ∧ Fintype.card I*h ≤ 1/4))
    (kill : ∀ i, (ownSpace c C D (fun k j => levelSpan F (d k (some j)) (z k (some j)) h) i).map
      (LinearMap.funLeft F F (q i)) ≤ LinearMap.ker (M i)) :
    energy s (fun _ => 1) (fun p => act M (subfamily T Z H (g p))) ≤
      payment s * Fintype.card K * ε * A := by
  let α : ℝ := 1/(16*(1+E))
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨a,w,old,_⟩ := exists_optimum hs (fun j => (multiplier_pos hα j).le)
    (fun _ : Unit => pack (subfamily T Z H))
  have cost : pathEnergy s (multiplier α) w ≤ A := old.energy_eq.symm.trans_le upper
  have small (p : H) := (list_weight_lt_quarter hs hs' hE old.cover.1 (cost.trans budget) p).le
  have sub (i : I) : Z i ⊆ D i := by
    intro x hx
    simpa only [hq] using (q i ⟨x,hx⟩).property
  let Y := fun k i => ↥(patch c C Z k i)
  let L := fun k i => LinearMap.funLeft F F (pick (patch_sub c inc k) i)
  let N := fun k i => LinearMap.funLeft F F (pick (patch_mono c C sub k) i)
  let f : Q → H := fun r => ⟨r.val,list r.property⟩
  have common (k : K) (r : Q) : act (L k) (subfamily T Z H (f r)) =
      act (N k) (subfamily T (patch c C D k) Q r) :=
    (patch_action (T r.val) (patch_sub c inc k)).trans
      (patch_action (T r.val) (patch_mono c C sub k)).symm
  have lower (k : K) : (1-ε)*A ≤ weighted s α (fun r => act (L k) (subfamily T Z H (f r))) := by
    have eq : (fun r => act (L k) (subfamily T Z H (f r))) = subfamily T (patch c C Z k) Q :=
      funext fun r => patch_action (T r.val) (patch_sub c inc k)
    rw [eq]
    exact core.trans (weighted_mono hs hα T (core_patch c inc k) Subset.rfl)
  have ref (k : K) : pathEnergy s (multiplier α) (z k) ≤ A := (opt k).energy_eq.symm.trans_le (price k)
  refine (family_gap (Y := Y) (T := subfamily T Z H) (D := fun k => subfamily T (patch c C D k) Q)
    hs hs' hα old.cover small (fun k => (opt k).cover) cost ref c f L N common lower
    (fixed_projection F c inc) M g hh cap (fun i => patch_kernel c inc sub
      (fun k j => levelSpan F (d k (some j)) (z k (some j)) h) q hq i (M i) (kill i))).trans_eq ?_
  ring

#check weighted_mono
#print axioms weighted_mono
#check patch_gap
#print axioms patch_gap
end SliceCore.TensorTransport.Power.ListPack
