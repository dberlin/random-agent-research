module
public import CrossArm
public import CrossGeneric

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Cross
open Classical Module Block Block.TensorBasis Band.Geometry
variable {K : Type} [Field K] [Infinite K] {m n p q : ℕ} {S U : Submodule K (Grid m n p → K)}

/-- Theorem 21, before conditional compression. A normal on the singleton
quotient detects the failure on the smaller bands in the physical grid. -/
theorem detect (H : Presentation S U q) (best : Best U)
    {T : Grid m n p → K} (bad : T ∉ S) (aug : U = S ⊔ Submodule.span K {T}) :
    ∀ V ∈ S, ∃ i, (probeEnvelope 4 q (i.1.val+1) (i.2.1.val+1) (i.2.2.val+1) ∧ target 4 H i) ∧
      T i ≠ V i := by
  obtain ⟨A⟩ := axis_cut H.X
  obtain ⟨B⟩ := axis_cut H.Y
  obtain ⟨C⟩ := axis_cut H.Z
  have sub : S ≤ U := aug.symm ▸ le_sup_left
  obtain ⟨L,supp,ann,unit⟩ := normal H A B C weightedKey bad aug
  have axes := all_axes H sub best A B C weightedKey (fun _ _ h => weightedKey_lt h)
    (lower_leads H sub best A B C) (fun H => high_axis H)
  intro V hv
  by_contra! same
  let O := tripleMap A.out B.out C.out
  have zero : ∑ i, L i * O (T - V) i = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases ne : L i = 0
    · rw [ne,zero_mul]
    apply mul_eq_zero_of_right
    apply out_zero
    intro j le
    apply sub_eq_zero.mpr
    apply same
    apply axes L supp ann i ne
    · have h := (show j.1.val ≤ (A.keep i.1).val from le.1).trans (A.bound _); omega
    · have h := (show j.2.1.val ≤ (B.keep i.2.1).val from le.2.1).trans (B.bound _); omega
    · have h := (show j.2.2.val ≤ (C.keep i.2.2).val from le.2.2).trans (C.bound _); omega
  simp only [O,map_sub,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,unit,ann V hv,sub_zero] at zero
  exact one_ne_zero zero

#check detect
#print axioms detect
end SliceCore.Corner.Cross
