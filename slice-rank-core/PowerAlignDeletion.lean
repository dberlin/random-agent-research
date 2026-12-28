module

public import PowerAlignCoordinate
public import PowerAlignAverage

/-! Deletion of one actual member, rather than the deletion of a basis
vector in a space of formal linear combinations of members. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Module Finset Filter Topology

variable {I F R : Type*} [Fintype I] [Field F] [Fintype R] [Nonempty R]
  {X : I → Type*} [∀ i, Fintype (X i)] {s : ℝ} {ρ : I → ℝ}
  {a : ∀ i, Basis (X i) F (X i → F)} {T : R → (∀ i, X i) → F} {w : ∀ i, X i → ℝ}

private theorem path_lower (opt : Optimum s ρ T a w) (hs : 1 < s) (hr : ∀ k, 0 < ρ k)
    (c : R → ∀ i, Basis (X i) F (X i → F)) (u z : R → ∀ i, X i → ℝ) (h : R → ℝ)
    (paths : ∀ r, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, Covers (c r) (T j)
      (memberPath s ρ (u r) (z r) (h r) t) (target r j t)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), pathEnergy s ρ w*(1-t/(Fintype.card R : ℝ))^s ≤
      (∑ r, pathEnergy s ρ (memberPath s ρ (u r) (z r) (h r) t))/(Fintype.card R : ℝ) := by
  filter_upwards [eventually_all.mpr paths,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht hi
  exact opt.average_lower hs hr hi c _ ht

/-- Every deletion has its own competing basis. The sum of the dominant
rates is bounded by the full optimum, even without assuming that these
competitors attain their respective minima. -/
theorem Optimum.member_rates (opt : Optimum s ρ T a w) (hs : 1 < s) (hs' : s ≤ 2)
    (hr : ∀ k, 0 < ρ k) (b : R → ∀ i, Basis (X i) F (X i → F))
    (v : R → ∀ i, X i → ℝ) (hv : ∀ r, Simultaneous (b r) (omitMember T r) (v r)) :
    let M := pathEnergy s ρ w
    let Δ := fun r => M-pathEnergy s ρ (v r)
    (∑ r, max (Δ r) (Real.sqrt (Δ r/lossScale s ρ))) ≤ M := by
  choose c u z h hu hz base price damage paths using fun r => opt.align_member hs r (b r) (hv r)
  have lower := path_lower opt hs hr c u z h paths
  have rates := member_sum hs hs' hr u z h hu hz base damage lower
  simp_rw [price] at rates
  exact rates

/-- Actual optimizers are constructed on all the deleted sublists. One
of the original members realizes both the linear and quadratic bounds. -/
theorem Optimum.member_deletion [Nonempty I] (opt : Optimum s ρ T a w)
    (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ k, 0 < ρ k) :
    let M := pathEnergy s ρ w
    let p := M/(Fintype.card R : ℝ)
    ∃ r b v, Optimum s ρ (omitMember T r) b v ∧
      M-pathEnergy s ρ v ≤ min p (lossScale s ρ*p^2) := by
  choose b v hv _ using fun r => exists_optimum hs (fun k => (hr k).le) (omitMember T r)
  choose c u z h hu hz base price damage paths using fun r => opt.align_member hs r (b r) (hv r).cover
  have lower := path_lower opt hs hr c u z h paths
  obtain ⟨r,loss⟩ := member_loss hs hs' hr u z h hu hz base damage lower
  rw [price] at loss
  exact ⟨r,b r,v r,hv r,loss⟩

#check Optimum.member_rates
#print axioms Optimum.member_rates
#check Optimum.member_deletion
#print axioms Optimum.member_deletion
end SliceCore.TensorTransport.Power
