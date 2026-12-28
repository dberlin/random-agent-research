module

public import PowerContractGap

/-! Reassemble the unprojected enlarged flags, not the reference flags.
On its own colour an enlarged alphabet may be relabelled isomorphically.
Outside that colour both comparison maps may be singular. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset Module TwoFlags

section Pull
variable {X Y Z W F : Type*} [Field F]
  {L : (X → F) →ₗ[F] (Y → F)} {N : (Z → F) →ₗ[F] (Y → F)} {M : (X → F) →ₗ[F] (W → F)}
  {a : Basis X F (X → F)} {d : Basis Z F (Z → F)} {b : Basis Y F (Y → F)}
  {w : X → ℝ} {u v : Y → ℝ} {z : Z → ℝ} {h : ℝ}

private theorem pull (iso : Function.Bijective L) (left : Transport (L ∘ a) w b u)
    (right : Transport (N ∘ d) z b v) (hh : 0 < h)
    (kill : ((levelSpan F d z h).map N).comap L ≤ LinearMap.ker M) :
    ∃ p : Basis Y F (X → F), Transport a w p u ∧ ∀ j, M (p j) ≠ 0 → v j ≤ h := by
  let e := LinearEquiv.ofBijective L iso
  let p := b.map e.symm
  have eq (j : Y) : L (p j) = b j := e.apply_symm_apply _
  refine ⟨p,⟨left.nonneg,fun t ht => ?_⟩,fun j alive => ?_⟩
  · have back : e.symm.toLinearMap ∘ (L ∘ a) = a := funext fun j => e.symm_apply_apply (a j)
    change levelSpan F (e.symm.toLinearMap ∘ b) u t = _
    rw [← map_levelSpan,left.span_eq t ht,map_levelSpan,back]
  · by_contra! high
    apply alive
    apply LinearMap.mem_ker.mp
    apply kill
    rw [Submodule.mem_comap,eq,map_levelSpan]
    exact (right.mem_iff hh j).mpr high.le
end Pull

variable {I F R P Q K : Type*} [Fintype I] [Nonempty I] [Field F] [Fintype K]
  {X W : I → Type*} {Y Z : K → I → Type*}
  [∀ i, Fintype (X i)] [∀ i, Fintype (W i)] [∀ k i, Fintype (Z k i)] [∀ k i, Fintype (Y k i)]
  {s h A B : ℝ} {ρ : I → ℝ} {T : R → (∀ i, X i) → F}
  {a : ∀ i, Basis (X i) F (X i → F)} {w : ∀ i, X i → ℝ}
  {D : ∀ k, Q → (∀ i, Z k i) → F} {d : ∀ k i, Basis (Z k i) F (Z k i → F)}
  {z : ∀ k i, Z k i → ℝ}

/-- The enlarged cover is fixed before any colour comparison. Only the
core needs to agree with the reference in each comparison, but the output
is the action on arbitrary enlarged members, not on the comparison family.
The kernel condition is just inclusion of projected high spaces when the
map `L (c i) i` is the identity. -/
theorem family_contraction (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ i, 0 < ρ i)
    (old : Simultaneous a T w) (ref : ∀ k, Simultaneous (d k) (D k) (z k))
    (upper : pathEnergy s ρ w ≤ A) (reference : ∀ k, pathEnergy s ρ (z k) ≤ A)
    (c : I → K) (f : K → Q → R) (L : ∀ k i, (X i → F) →ₗ[F] (Y k i → F))
    (N : ∀ k i, (Z k i → F) →ₗ[F] (Y k i → F))
    (common : ∀ k q, act (L k) (T (f k q)) = act (N k) (D k q))
    (lower : ∀ k, B ≤ energy s ρ (fun q => act (L k) (T (f k q))))
    (fixed : ∀ i, Function.Bijective (L (c i) i))
    (M : ∀ i, (X i → F) →ₗ[F] (W i → F)) (g : P → R)
    (hh : 0 < h) (cap : Fintype.card I*h ≤ allowance s)
    (kill : ∀ i, ((levelSpan F (d (c i) i) (z (c i) i) h).map (N (c i) i)).comap (L (c i) i) ≤
      LinearMap.ker (M i)) :
    energy s ρ (fun p => act M (T (g p))) ≤ payment s * Fintype.card K * (A-B) := by
  choose b u v left right using fun k i => exists_common_transport (Pi.basisFun F (Y k i))
    (L k i ∘ a i) (w i) (N k i ∘ d k i) (z k i)
  choose p hp low using fun i => pull (fixed i) (left (c i) i) (right (c i) i) hh (kill i)
  let U := fun i => u (c i) i
  let V := fun i => v (c i) i
  have hu : 0 ≤ U := fun i => (left (c i) i).nonneg
  have hv : 0 ≤ V := fun i => (right (c i) i).nonneg
  have cover (r : R) : Covers p (T r) U 1 := (old.covers r).changeBasis hp
  have bound := survivor_bound hs hs' hr hu hv cover M g hh.le cap low
  rw [mul_assoc]
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ (payment_pos hs).le)
  let G := fun k i => ∑ j, ρ i*gap s (u k i j) (v k i j)
  exact diagonal_gap c G (fun k i => sum_nonneg fun j _ => mul_nonneg (hr i).le
    (gap_nonneg hs ((left k i).nonneg j) ((right k i).nonneg j)))
    (fun k => comparison_gap hs hr old (ref k) (f k) (common k) (left k) (right k) upper
      (reference k) (lower k))

#check family_contraction
#print axioms family_contraction
end SliceCore.TensorTransport.Power
