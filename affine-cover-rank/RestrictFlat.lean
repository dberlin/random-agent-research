import FlatSlicing

namespace AffineCoverRank.Flats
noncomputable section
variable {d n : ℕ}

/-- Retract onto a coset of the prescribed direction retaining enough Walsh support. -/
theorem restrict_flat (h : Cube d → ℝ) (H : Space d) :
    ∃ (A : Cube d →ₗ[ZMod 2] Cube d) (a : Cube d), LinearMap.range A = perp H ∧
      (∀ x, x+a ∈ perp H → A x+a = x) ∧ (∀ x, A x+a+a ∈ perp H) ∧
      sp h ≤ 4^dim H * sp (fun x => h (A x+a)) := by
  obtain ⟨c,_,hs⟩ := subslice h 0 (bot_le : ⊥ ≤ H)
  simp only [dim,finrank_bot,pow_zero,one_mul] at hs
  obtain ⟨B,hb⟩ := (inc (perp H)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (inc_inj _))
  let A := (inc (perp H)).comp B
  have mem (x) : A x ∈ perp H := inc_mem _ _
  have fixed (x) (hx : x ∈ perp H) : A x = x := by
    rw [← inc_range (perp H)] at hx
    obtain ⟨y,rfl⟩ := hx
    rw [show A = (inc (perp H)).comp B from rfl,LinearMap.comp_apply,
      ← LinearMap.comp_apply B,hb,LinearMap.id_apply]
  let a := A c+c
  have zero : A a = 0 := by rw [show a = A c+c from rfl,map_add,fixed _ (mem c),add_self_cube]
  refine ⟨A,a,le_antisymm ?_ ?_,fun x hx => ?_,fun x => ?_,
    ((local_bottom h 0).trans hs).trans (Nat.mul_le_mul_left _ (local_le ?_))⟩
  · rintro _ ⟨x,rfl⟩; exact mem x
  · exact fun x hx => ⟨x,fixed x hx⟩
  · have e := fixed _ hx
    rw [map_add,zero,add_zero] at e
    rw [e,add_assoc,add_self_cube,add_zero]
  · rw [add_assoc,add_self_cube,add_zero]; exact mem x
  · intro x hx
    rw [show a = A c+c from rfl,← add_assoc,← map_add,fixed _ hx,add_assoc,add_self_cube,
      add_zero]

/-- Restriction loses at most the codimension of the chosen flat in normal rank. -/
theorem restricted_rank (v : Fin n → Cube d) (H : Space d)
    (A : Cube d →ₗ[ZMod 2] Cube d) (ha : LinearMap.range A = perp H) :
    dim (Submodule.span (ZMod 2) (Set.range v)) ≤
      dim (Submodule.span (ZMod 2) (Set.range (fun i => tr A (v i)))) + dim H := by
  have hk : LinearMap.ker (tr A) ≤ H := by
    rw [← perp_perp H,← ha]
    intro u hu
    apply mem_perp.mpr
    rintro _ ⟨x,rfl⟩
    rw [← dot_tr,LinearMap.mem_ker.mp hu,dot_comm,dot_zero]
  let W := Submodule.span (ZMod 2) (Set.range v)
  have e := rank_transfer (tr A) W ⊤
  rw [Submodule.comap_top,inf_top_eq,inf_top_eq,eq_sub_iff_add_eq] at e
  have rank : dim W = dim (W.map (tr A)) + dim (W ⊓ LinearMap.ker (tr A)) := by
    exact_mod_cast e.symm
  have image : W.map (tr A) = Submodule.span (ZMod 2) (Set.range (fun i => tr A (v i))) := by
    rw [show W = Submodule.span (ZMod 2) (Set.range v) from rfl,Submodule.map_span,
      ← Set.range_comp]
    rfl
  rw [image] at rank
  exact rank.trans_le (Nat.add_le_add_left (Submodule.finrank_mono (inf_le_right.trans hk)) _)

end
end AffineCoverRank.Flats
