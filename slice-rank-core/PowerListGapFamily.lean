module

public import PowerListGap

/-! The pullback of a common adapted basis is only used on the active
axis in its own colour. The enlarged list basis and weights stay fixed. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.ListPack
open Classical Module Finset TwoFlags

section Pull
variable {X Y Z W F : Type*} [Field F]
  {L : (X → F) →ₗ[F] (Y → F)} {N : (Z → F) →ₗ[F] (Y → F)} {M : (X → F) →ₗ[F] (W → F)}
  {a : Basis X F (X → F)} {d : Basis Z F (Z → F)} {b : Basis Y F (Y → F)}
  {w : X → ℝ} {u v : Y → ℝ} {z : Z → ℝ} {h : ℝ}

private theorem pull_active (iso : Function.Bijective L) (left : Transport (L ∘ a) w b u)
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

universe u
variable {I F P K : Type*} [Fintype I] [Nonempty I] [Field F] [Fintype K]
  {H Q : Type u} [Fintype H] [Fintype Q]
  {X : I → Type u} {W : I → Type*} {Y Z : K → I → Type u}
  [∀ i, Fintype (X i)] [∀ i, Fintype (W i)] [∀ k i, Fintype (Z k i)] [∀ k i, Fintype (Y k i)]
  {s h A B α : ℝ} {T : H → (∀ i, X i) → F}
  {a : ∀ j, Basis (Axes H X j) F (Axes H X j → F)} {w : ∀ j, Axes H X j → ℝ}
  {D : ∀ k, Q → (∀ i, Z k i) → F}
  {d : ∀ k j, Basis (Axes Q (Z k) j) F (Axes Q (Z k) j → F)}
  {z : ∀ k j, Axes Q (Z k) j → ℝ}

/-- A single cover of the enlarged packed tensor suffices. Member
selection `g` at the output is independent of the comparison list `f`.
No bijectivity on lists or off-colour axes is used. -/
theorem family_gap (hs : 1 < s) (hs' : s ≤ 2) (hα : 0 < α)
    (old : Simultaneous a (fun _ : Unit => pack T) w) (small : ∀ p, w none p ≤ 1/4)
    (ref : ∀ k, Simultaneous (d k) (fun _ : Unit => pack (D k)) (z k))
    (upper : pathEnergy s (multiplier α) w ≤ A)
    (price : ∀ k, pathEnergy s (multiplier α) (z k) ≤ A)
    (c : I → K) (f : Q → H) (L : ∀ k i, (X i → F) →ₗ[F] (Y k i → F))
    (N : ∀ k i, (Z k i → F) →ₗ[F] (Y k i → F))
    (common : ∀ k q, act (L k) (T (f q)) = act (N k) (D k q))
    (lower : ∀ k, B ≤ weighted s α (fun q => act (L k) (T (f q))))
    (fixed : ∀ i, Function.Bijective (L (c i) i))
    (M : ∀ i, (X i → F) →ₗ[F] (W i → F)) (g : P → H)
    (hh : 0 < h) (cap : Fintype.card I*h ≤ 1/8 ∨ (s = 2 ∧ Fintype.card I*h ≤ 1/4))
    (kill : ∀ i, ((levelSpan F (d (c i) (some i)) (z (c i) (some i)) h).map
      (N (c i) i)).comap (L (c i) i) ≤ LinearMap.ker (M i)) :
    energy s (fun _ => 1) (fun p => act M (T (g p))) ≤ payment s * Fintype.card K * (A-B) := by
  choose b u v left right using fun k j => exists_common_transport (Pi.basisFun F (Axes Q (Y k) j))
    (axisMap f (L k) j ∘ a j) (w j) (axisMap (id : Q → Q) (N k) j ∘ d k j) (z k j)
  choose p hp low using fun i => pull_active (fixed i) (left (c i) (some i))
    (right (c i) (some i)) hh (kill i)
  let U := fun i => u (c i) (some i)
  let V := fun i => v (c i) (some i)
  have hu : 0 ≤ U := fun i => (left (c i) (some i)).nonneg
  have hv : 0 ≤ V := fun i => (right (c i) (some i)).nonneg
  have cov (r : H) : Covers p (T r) U (3/4) := by
    have hc := (partial_demand (old.covers ()) small).2 r
    rw [show (1 : ℝ)-1/4 = 3/4 by norm_num] at hc
    exact hc.changeBasis hp
  have bound := partial_survivor hs hs' (fun _ => zero_lt_one) hu hv cov M g hh.le cap low
  rw [mul_assoc]
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ (payment_pos hs).le)
  let G := fun k i => ∑ j, (1:ℝ)*gap s (u k (some i) j) (v k (some i) j)
  exact diagonal_gap c G (fun k i => sum_nonneg fun j _ => mul_nonneg zero_le_one
    (gap_nonneg hs ((left k (some i)).nonneg j) ((right k (some i)).nonneg j)))
    (fun k => active_gap hs hα old (ref k) f (common k) (left k) (right k) upper
      (price k) (lower k))

#check family_gap
#print axioms family_gap
end SliceCore.TensorTransport.Power.ListPack
