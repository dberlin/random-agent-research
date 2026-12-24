module

public import JointPrice

@[expose] public section
namespace SliceCore.Block.JointKernel
open Module Submodule

private theorem finrank_pivot {K I : Type} [Field K] [Fintype I]
    (A : Set (I → K)) (T : Submodule K (I → K)) (i : I) (u : I → K)
    (hu : u ∈ A) (hi : u i ≠ 0) (hle : T ≤ span K A)
    (hz : ∀ v ∈ T, v i = 0) (hc : ∀ v ∈ A, u i • v - v i • u ∈ T) :
    finrank K (span K A) = finrank K T + 1 := by
  let L := span K ({u} : Set (I → K))
  have hul : u ∈ L := subset_span (Set.mem_singleton u)
  have split : span K A = T ⊔ L := by
    refine le_antisymm (span_le.mpr ?_) (sup_le hle (span_mono (Set.singleton_subset_iff.mpr hu)))
    intro v hv
    apply ((T ⊔ L : Submodule K (I → K)).smul_mem_iff hi).mp
    exact mem_sup.mpr ⟨_, hc v hv, _, L.smul_mem (v i) hul, sub_add_cancel _ _⟩
  have meet : T ⊓ L = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro v hv
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hv.2
    have ha : a * u i = 0 := hz _ hv.1
    rw [(mul_eq_zero.mp ha).resolve_right hi, zero_smul]
    exact zero_mem _
  have h := finrank_sup_add_finrank_inf_eq T L
  have hu0 : u ≠ 0 := fun e => hi (congrFun e i)
  rw [← split, meet, finrank_bot, Nat.add_zero, show finrank K L = 1 from
    finrank_span_singleton hu0] at h
  exact h

/-- Cancelling a common pivot removes exactly one dimension over each field. -/
theorem finrank_initial {F k I : Type} [Field F] [Field k] [Fintype I]
    (R : Submodule F (I → F) → Set (I → k)) (monoR : Monotone R)
    (zeroR : ∀ v ∈ R ⊥, v = 0)
    (pivot : ∀ S : Submodule F (I → F), S ≠ ⊥ →
      ∃ i : I, (∃ w ∈ S, w i ≠ 0) ∧ (∃ v ∈ R S, v i ≠ 0))
    (vanish : ∀ (S : Submodule F (I → F)) (i : I),
      (∀ w ∈ S, w i = 0) → ∀ v ∈ R S, v i = 0)
    (cancel : ∀ (S : Submodule F (I → F)) (i : I), ∀ u ∈ R S, ∀ v ∈ R S,
      u i • v - v i • u ∈ R (S ⊓ LinearMap.ker (LinearMap.proj i)))
    (S : Submodule F (I → F)) : finrank k (span k (R S)) = finrank F S := by
  generalize hn : finrank F S = n
  induction n using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hS : S = ⊥
    · subst S
      have hz : span k (R ⊥) = ⊥ :=
        eq_bot_iff.mpr (span_le.mpr (fun v hv => zeroR v hv))
      rw [hz, ← hn, finrank_bot, finrank_bot]
    obtain ⟨i, ⟨w, hw, hwi⟩, ⟨u, hu, hui⟩⟩ := pivot S hS
    let T : Submodule F (I → F) := S ⊓ LinearMap.ker (LinearMap.proj i)
    have ht : T ≤ S := inf_le_left
    have hz : ∀ v ∈ T, v i = 0 := fun _ hv => hv.2
    have step := finrank_pivot (S : Set (I → F)) T i w hw hwi (by rwa [span_eq]) hz
      (fun v hv => ⟨S.sub_mem (S.smul_mem _ hv) (S.smul_mem _ hw), by
        change w i * v i - v i * w i = 0
        exact sub_eq_zero.mpr (mul_comm _ _)⟩)
    rw [span_eq, hn] at step
    have hker : span k (R T) ≤ LinearMap.ker (LinearMap.proj i) :=
      span_le.mpr (fun v hv => vanish T i hz v hv)
    have drop := finrank_pivot (R S) (span k (R T)) i u hu hui (span_mono (monoR ht))
      (fun _ hv => hker hv) (fun v hv => subset_span (cancel S i u hu v hv))
    rw [drop, ih (finrank F T) (by omega) T rfl, step]

#check finrank_initial
#print axioms finrank_initial
end SliceCore.Block.JointKernel
