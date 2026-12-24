module

public import Proxy
import Mathlib.Logic.Equiv.Prod

@[expose] public section
noncomputable section
namespace SliceCore.Proxy
open Classical

variable {I V F : Type} [Field F] [Fintype I] [Fintype V]

private theorem output_fibres (T : (I → V) → F) (s : I) (h : I → V → F) :
    output T s h = ∑ y : {i // i ≠ s} → V,
      (∏ i ∈ Finset.univ.erase s, if e : i = s then 1 else h i (y ⟨i, e⟩)) •
        (fun v => T ((Equiv.funSplitAt s V).symm (v, y))) := by
  funext v
  unfold output
  rw [← (Equiv.funSplitAt s V).symm.sum_comp, Fintype.sum_prod_type_right, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro y _
  let x (u : V) := (Equiv.funSplitAt s V).symm (u, y)
  have xs (u : V) : x u s = u := by simp [x]
  rw [Finset.sum_eq_single v]
  · rw [ite_eq_left (xs v), Pi.smul_apply, smul_eq_mul, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have ne := (Finset.mem_erase.mp hi).1
    simp only [Equiv.funSplitAt_symm_apply, dite_eq_right ne]
  · intro u _ ne
    exact ite_eq_right (show x u s ≠ v by rw [xs]; exact ne)
  · simp

/-- Contracting the other axes commutes with any linear map on the output fibres. -/
theorem output_along (T : (I → V) → F) (s : I) (L : (V → F) →ₗ[F] (V → F))
    (h : I → V → F) : output (along s L T) s h = L (output T s h) := by
  rw [output_fibres, output_fibres, map_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_smul]
  congr 1
  let x (v : V) := (Equiv.funSplitAt s V).symm (v, y)
  have upd (v u : V) : Function.update (x v) s u = x u := by
    funext i
    by_cases hi : i = s
    · subst i; simp [x]
    · simp only [Function.update_of_ne hi, x, Equiv.funSplitAt_symm_apply, dite_eq_right hi]
  funext v
  change L (fun u => T (Function.update (x v) s u)) (x v s) = L (fun u => T (x u)) v
  simp only [upd, show x v s = v by simp [x]]

/-- A cut invisible on affordable residuals preserves every prescribed factor list
strictly below budget, in both directions. -/
theorem cut_iff {k l : ℕ} {T : (I → V) → F} (s : I) (a b : V → F)
    (kill : ∀ {A : Type} [Fintype A] (loc : A → I) (d : A → V → F),
      Fintype.card A + Module.finrank F (residual T s loc d) ≤ k →
      ∀ y ∈ residual T s loc d, a ⬝ᵥ y = 0)
    (hl : l < k) (slot : Fin l → I) (f : Fin l → V → F) :
    Vanishes T slot f ↔ Vanishes (along s (cut a b) T) slot f := by
  -- Either vanishing certificate bounds the original residual, at a cost of
  -- at most one extra direction for the difference between the two outputs.
  have same (U : (I → V) → F) (van : Vanishes U slot f)
      (back : ∀ h, ∃ c : F, output T s h = output U s h + c • b) :
      ∀ h, Meets slot f h → test (along s (cut a b) T) h = test T h := by
    obtain ⟨D, rfl, rfl⟩ := van.decompose
    let A := {j // D.slot j ≠ s}
    let B := {j // D.slot j = s}
    let loc (j : A) := D.slot j
    let d (j : A) := D.factor j
    let g : Option B → V → F := fun j => match j with
      | none => b
      | some i => D.factor i
    have sub : residual T s loc d ≤ Submodule.span F (Set.range g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨c, eq⟩ := back h
      rw [eq]
      apply Submodule.add_mem
      · have le : Submodule.span F (Set.range (fun j : B => D.factor j)) ≤
            Submodule.span F (Set.range g) := by
          apply Submodule.span_mono
          rintro _ ⟨j, rfl⟩
          exact ⟨some j, rfl⟩
        exact le (D.output_mem s h (fun j hj => hh ⟨j, hj⟩))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)
    have price : Fintype.card A + Module.finrank F (residual T s loc d) ≤ k := by
      have dim := (Submodule.finrank_mono sub).trans (finrank_range_le_card g)
      rw [Fintype.card_option] at dim
      have count : Fintype.card B + Fintype.card A = l := by
        simpa only [Fintype.card_sum, Fintype.card_fin] using
          Fintype.card_congr (Equiv.sumCompl (fun j => D.slot j = s))
      omega
    intro h hh
    have mem : output T s h ∈ residual T s loc d :=
      Submodule.subset_span ⟨h, fun j => hh j, rfl⟩
    have fix : cut a b (output T s h) = output T s h := by
      change output T s h - (a ⬝ᵥ output T s h) • b = _
      rw [kill loc d price _ mem, zero_smul, sub_zero]
    rw [← output_dot _ s, output_along, fix, output_dot]
  constructor
  · intro van h hh
    rw [same T van (fun _ => ⟨0, by simp⟩) h hh]
    exact van h hh
  · intro van h hh
    have back (u : I → V → F) : ∃ c : F,
        output T s u = output (along s (cut a b) T) s u + c • b := by
      refine ⟨a ⬝ᵥ output T s u, ?_⟩
      rw [output_along]
      exact (sub_add_cancel _ _).symm
    rw [← same _ van back h hh]
    exact van h hh

#print axioms output_along
#print axioms cut_iff

end SliceCore.Proxy
