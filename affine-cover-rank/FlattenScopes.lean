import FlatGeometry

namespace AffineCoverRank.Flats
variable {d : ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
lemma joint_zero (W : I → Space d) (x : Cube d) :
    x ∈ perp (⨆ i : I, W i) ↔ ∀ i, tr (inc (W i)) x = 0 := by
  constructor
  · exact fun hx i => perp_anti (le_iSup W i) hx
  · intro hx
    let U := ⨅ i : I, perp (W i)
    have h : (⨆ i : I, W i) ≤ perp U := by
      apply iSup_le
      intro i
      exact (perp_perp (W i)) ▸ perp_anti (iInf_le (fun j => perp (W j)) i)
    have hs : Submodule.span (ZMod 2) {x} ≤ U := by
      apply le_iInf
      intro i
      apply Submodule.span_le.mpr
      rintro _ (rfl : _ = x)
      exact hx i
    have hU : x ∈ U := hs (Submodule.subset_span (Set.mem_singleton x))
    exact perp_anti h (by rwa [perp_perp])

theorem flatten_scopes (W : I → Space d) :
    ∃ (n : ℕ) (group : Fin n → I) (v : Fin n → Cube d),
      n = ∑ i, dim (W i) ∧ Submodule.span (ZMod 2) (Set.range v) = (⨆ i : I, W i) ∧
      (∀ i x, tr (inc (W i)) x = 0 ↔ ∀ j, group j = i → dot (v j) x = 0) := by
  classical
  let J := Σ i : I, Fin (dim (W i))
  let e := (Fintype.equivFin J).symm
  let row (p : J) := inc (W p.1) (Pi.single p.2 1)
  let v := row ∘ e
  have get (p : J) : v (e.symm p) = row p := by
    change row (e (e.symm p)) = row p
    rw [e.apply_symm_apply]
  refine ⟨Fintype.card J, fun j => (e j).1, v, by simp [J, Fintype.card_sigma], ?_, ?_⟩
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact le_iSup W (e j).1 (inc_mem _ _)
    · apply iSup_le
      intro i y hy
      rw [← inc_range (W i)] at hy
      obtain ⟨z,rfl⟩ := hy
      have hz : ∑ k, z k • (Pi.single k 1 : Cube (dim (W i))) = z := by
        funext k; simp [Pi.single_apply]
      rw [← hz, map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [map_smul]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      refine ⟨e.symm ⟨i,k⟩, ?_⟩
      rw [get]
  · intro i x
    constructor
    · rintro h j rfl
      rw [dot_comm]
      exact congrFun h (e j).2
    · intro h
      funext k
      have hk := h (e.symm ⟨i,k⟩) (by simp)
      rw [dot_comm, get] at hk
      exact hk

end AffineCoverRank.Flats
