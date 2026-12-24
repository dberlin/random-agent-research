module
public import Relations
public import Vanishing
import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section
noncomputable section
namespace SliceCore
open Classical
variable {I V F : Type} [Fintype I] [Fintype V] [Field F] {k : ℕ} {T : (I → V) → F}

theorem Decomp.output_mem (D : Decomp T k) (s : I) (h : I → V → F)
    (hh : ∀ j, D.slot j ≠ s → D.factor j ⬝ᵥ h (D.slot j) = 0) :
    output T s h ∈ Submodule.span F
      (Set.range (fun j : {j // D.slot j = s} => D.factor j)) := by
  by_contra hn
  obtain ⟨L, ne, ker⟩ := Submodule.exists_le_ker_of_notMem hn
  let u : V → F := fun v => L (Pi.single v 1)
  have repr (y : V → F) : L y = y ⬝ᵥ u := by
    have e : (∑ v, y v • (Pi.single v 1 : V → F)) = y := by
      funext w
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      L y = L (∑ v, y v • (Pi.single v 1 : V → F)) := congrArg L e.symm
      _ = y ⬝ᵥ u := by simp [dotProduct, u]
  let g := Function.update h s u
  have eq : output T s g = output T s h := by
    funext v
    unfold output
    apply Finset.sum_congr rfl
    intro x _
    have same : (∏ i ∈ Finset.univ.erase s, g i (x i)) =
        ∏ i ∈ Finset.univ.erase s, h i (x i) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [show g i = h i from Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _]
    rw [same]
  apply ne
  rw [repr, ← eq, ← show g s = u from Function.update_self _ _ _, output_dot]
  apply D.vanishes
  intro j
  by_cases e : D.slot j = s
  · rw [e, show g s = u from Function.update_self _ _ _, ← repr]
    exact ker (Submodule.subset_span ⟨⟨j, e⟩, rfl⟩)
  · exact (show g (D.slot j) = h (D.slot j) from Function.update_of_ne e _ _) ▸ hh j e

private theorem residual_cost (rank : HasRank T k) (s : I) {J : Type} [Fintype J]
    (slot : J → I) (f : J → V → F) :
    k ≤ Fintype.card J + Module.finrank F (residual T s slot f) := by
  let m := Module.finrank F (residual T s slot f)
  obtain ⟨b, _, span, _⟩ := Submodule.exists_fun_fin_finrank_span_eq F
    {u | ∃ h, Meets slot f h ∧ output T s h = u}
  change Submodule.span F (Set.range b) = residual T s slot f at span
  let e : J ⊕ Fin m ≃ Fin (Fintype.card J + m) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin])
  have van : Vanishes T (fun i => Sum.elim slot (fun _ => s) (e.symm i))
      (fun i => Sum.elim f b (e.symm i)) := by
    intro h hh
    have both : Meets (Sum.elim slot (fun _ : Fin m => s)) (Sum.elim f b) h := by
      intro x
      obtain ⟨i, rfl⟩ := e.symm.surjective x
      exact hh i
    have meet : Meets slot f h := fun j => both (.inl j)
    have mem : output T s h ∈ Submodule.span F (Set.range b) := by
      rw [span]
      exact Submodule.subset_span ⟨h, meet, rfl⟩
    rw [← output_dot T s, dotProduct_comm]
    apply kill_span _ mem
    intro j
    rw [dotProduct_comm]
    exact both (.inr j)
  obtain ⟨D, _, _⟩ := van.decompose
  exact rank.2 _ ⟨D⟩

theorem minimal_kill (rank : HasRank T k) (D : Decomp T k) (s : I)
    (p : V → Poly k I V F) (hp : ∀ c, p ⬝ᵥ generic k T s c = 0)
    (j : Fin k) (hj : D.slot j = s) :
    p ⬝ᵥ constVec (Vars k I V) (D.factor j) = 0 := by
  let J := {j // D.slot j ≠ s}
  let B := {j // D.slot j = s}
  let b := fun j : B => D.factor j
  let slot := fun j : J => D.slot j
  let f := fun j : J => D.factor j
  let R := residual T s slot f
  let S := Submodule.span F (Set.range b)
  have le : R ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h, hh, rfl⟩
    exact D.output_mem s h fun l hl => hh ⟨l, hl⟩
  have card : Fintype.card B + Fintype.card J = k := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using
      Fintype.card_congr (Equiv.sumCompl (fun j => D.slot j = s))
  have upper : Module.finrank F S ≤ Fintype.card B := finrank_range_le_card b
  have lower : k ≤ Fintype.card J + Module.finrank F R := residual_cost rank s slot f
  have eq : R = S := Submodule.eq_of_le_of_finrank_le le (by omega)
  apply relation hp slot f
  · change Fintype.card J + Module.finrank F R ≤ k
    rw [eq]
    omega
  · change D.factor j ∈ R
    rw [eq]
    exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

#print axioms Decomp.output_mem
#print axioms minimal_kill
end SliceCore
