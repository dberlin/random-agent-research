import FlatGeometry

/-! One high-gain selection; the bound also covers empty families. -/
namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {d w : ℕ} {I : Type} [Fintype I]

/-- Maximize rank among sets paying more than half a width per selected
scope, allowing one last width of overshoot. No tie-breaking is needed. -/
theorem select_scopes (W : I → Space d) (width : ∀ i, dim (W i) ≤ w) (r : ℕ) :
    ∃ S : Finset I, S.card*w ≤ 2*(r+w) ∧
      (r ≤ dim (⨆ i : S, W i) ∨
        ∀ i, 2 * dim ((⨆ j : S, W j) ⊔ W i) ≤ 2 * dim (⨆ j : S, W j) + w) := by
  classical
  let rank := fun S : Finset I => dim (S.sup W)
  let feasible := (univ : Finset (Finset I)).filter fun S =>
    S.card*w ≤ 2*rank S ∧ rank S ≤ r+w
  have start : ∅ ∈ feasible := by
    have zero : rank ∅ = 0 := by
      unfold rank
      rw [Finset.sup_empty]; simp [dim]
    exact mem_filter.mpr ⟨mem_univ _,by simp [zero]⟩
  obtain ⟨S,hs,hmax⟩ := exists_max_image feasible rank ⟨_,start⟩
  obtain ⟨hpay,hcap⟩ := (mem_filter.mp hs).2
  have span : (⨆ i : S, W i) = S.sup W := by
    apply le_antisymm
    · exact iSup_le fun i => le_sup i.property
    · exact Finset.sup_le_iff.mpr fun i hi => le_iSup (fun j : S => W j) ⟨i,hi⟩
  refine ⟨S,by omega,?_⟩
  rw [span]
  by_cases done : r ≤ rank S
  · exact Or.inl done
  refine Or.inr fun i => ?_
  by_contra! gain
  have hi : i ∉ S := by
    intro hi
    rw [sup_eq_left.mpr (le_sup (f := W) hi)] at gain
    omega
  have next : rank (insert i S) = dim (S.sup W ⊔ W i) := by
    rw [show rank (insert i S) = dim ((insert i S).sup W) from rfl,sup_insert,sup_comm]
  have budget : rank (insert i S) ≤ rank S + w := by
    rw [next]
    have := dim_mod (S.sup W) (W i)
    have wi := width i
    change _ ≤ dim (S.sup W) + w
    omega
  have grow : 2*rank S + w < 2*rank (insert i S) := by rw [next]; exact gain
  have ok : insert i S ∈ feasible := by
    apply mem_filter.mpr
    rw [card_insert_of_notMem hi,add_mul,one_mul]
    exact ⟨mem_univ _,by omega,by omega⟩
  have := hmax _ ok
  omega

end
end AffineCoverRank.Flats
