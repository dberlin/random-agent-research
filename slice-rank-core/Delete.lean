module

public import MinimalFactor
public import Mathlib.Data.Fintype.Option

@[expose] public section
noncomputable section
namespace SliceCore
open Classical MvPolynomial
variable {I V F : Type} [Field F] [Fintype I] [Fintype V] {k l : ℕ}

def dropRow (T : (I → V) → F) (s : I) (u : V) (x : I → V) : F :=
  if x s = u then 0 else T x

omit [Fintype I] [Fintype V] in
theorem delete_feasible {T : (I → V) → F} {s : I} {u : V} {slot : Fin l → I}
    (ok : Feasible T slot) : Feasible (dropRow T s u) slot := by
  obtain ⟨D, rfl⟩ := ok
  let f j v := if D.slot j = s ∧ v = u then 0 else D.factor j v
  let g j x := if D.slot j ≠ s ∧ x s = u then 0 else D.rest j x
  refine ⟨⟨D.slot, f, g, ?_, ?_⟩, rfl⟩
  · intro j x y he
    unfold g
    rw [D.away j x y he]
    by_cases e : D.slot j = s
    · simp [e]
    · rw [he s (Ne.symm e)]
  · intro x
    by_cases hx : x s = u
    · rw [dropRow, ite_eq_left hx]
      symm
      apply Finset.sum_eq_zero
      intro j _
      by_cases e : D.slot j = s <;> simp [f, g, e, hx]
    · rw [dropRow, ite_eq_right hx, D.eq_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases e : D.slot j = s <;> simp [f, g, e, hx]

private def point (F : Type) [Field F] (u v : V) : F := if v = u then 1 else 0

private theorem undo {T : (I → V) → F} (s : I) (u : V) (h : I → V → F) :
    output T s h = output (dropRow T s u) s h + output T s h u • point F u := by
  funext v
  by_cases e : v = u
  · subst v
    have hz : output (dropRow T s u) s h u = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      by_cases he : x s = u <;> simp [dropRow, he]
    simp [point, hz]
  · simp only [Pi.add_apply, Pi.smul_apply, point, ite_eq_right e, smul_zero, add_zero, output]
    apply Finset.sum_congr rfl
    intro x _
    by_cases he : x s = v
    · simp [dropRow, he, e]
    · simp [he]

/-- A polynomial dependence with a nonzero coefficient at `u` gives a base-field
functional there. Selecting one monomial avoids specialization over a small field. -/
private theorem recover {T : (I → V) → F} {s : I} {u : V} {p : V → Poly k I V F}
    (hp : ∀ c, p ⬝ᵥ generic k T s c = 0) (hu : p u ≠ 0) (hl : l < k)
    (D : Decomp (dropRow T s u) l) :
    ∃ a : V → F, a u ≠ 0 ∧ ∀ h : I → V → F,
      (∀ j, D.slot j ≠ s → D.factor j ⬝ᵥ h (D.slot j) = 0) → a ⬝ᵥ output T s h = 0 := by
  let J := {j // D.slot j ≠ s}
  let B := {j // D.slot j = s}
  let slot (j : J) := D.slot j
  let f (j : J) := D.factor j
  let b : Option B → V → F := fun j => match j with
    | none => point F u
    | some i => D.factor i
  have sub : residual T s slot f ≤ Submodule.span F (Set.range b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h, hh, rfl⟩
    rw [undo s u h]
    apply Submodule.add_mem
    · have le : Submodule.span F (Set.range (fun j : B => D.factor j)) ≤
          Submodule.span F (Set.range b) := by
        apply Submodule.span_mono
        rintro _ ⟨j, rfl⟩
        exact ⟨some j, rfl⟩
      exact le (D.output_mem s h (fun j hj => hh ⟨j,hj⟩))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)
  have price : Fintype.card J + Module.finrank F (residual T s slot f) ≤ k := by
    have dim := (Submodule.finrank_mono sub).trans (finrank_range_le_card b)
    rw [Fintype.card_option] at dim
    have count : Fintype.card J = l - Fintype.card B := by
      simp [J, B]
    have cb : Fintype.card B ≤ l := by
      simpa using Fintype.card_le_of_injective (fun j : B => (j : Fin l)) Subtype.val_injective
    omega
  obtain ⟨m, hm⟩ : ∃ m, (p u).coeff m ≠ 0 := by
    by_contra! hn
    exact hu (MvPolynomial.ext _ _ (fun m => by simp [hn]))
  refine ⟨fun v => (p v).coeff m, hm, ?_⟩
  intro h hh
  have mem : output T s h ∈ residual T s slot f :=
    Submodule.subset_span ⟨h, fun j => hh j j.property, rfl⟩
  have he := congrArg (fun g : Poly k I V F => g.coeff m) (relation hp slot f price mem)
  rw [dotProduct_comm] at he ⊢
  simpa [dotProduct, constVec, coeff_sum, coeff_C_mul] using he

/-- Restoration changes only the one-coordinate factors in the deleted slot. -/
theorem drop_iff {T : (I → V) → F} {s : I} {u : V} {p : V → Poly k I V F}
    (hp : ∀ c, p ⬝ᵥ generic k T s c = 0) (hu : p u ≠ 0) (hl : l < k) (slot : Fin l → I) :
    Feasible (dropRow T s u) slot ↔ Feasible T slot := by
  refine ⟨?_, delete_feasible⟩
  rintro ⟨D, rfl⟩
  obtain ⟨a, ha, kill⟩ := recover hp hu hl D
  let L : (V → F) →ₗ[F] (V → F) := {
    toFun := fun y => y - ((a ⬝ᵥ y) / a u) • point F u
    map_add' := by
      intro y z
      rw [dotProduct_add, add_div, add_smul, add_sub_add_comm]
    map_smul' := by
      intro c y
      simp only [dotProduct_smul, smul_eq_mul, mul_div_assoc, RingHom.id_apply, smul_sub, smul_smul] }
  let f j := if D.slot j = s then L (D.factor j) else D.factor j
  have van : Vanishes T D.slot f := by
    intro h hh
    have valid (j) (ne : D.slot j ≠ s) : D.factor j ⬝ᵥ h (D.slot j) = 0 := by
      simpa [f, ne] using hh j
    have eq : L (output (dropRow T s u) s h) = output T s h := by
      have hz := kill h valid
      rw [undo s u h, dotProduct_add, dotProduct_smul] at hz
      have dot : a ⬝ᵥ point F u = a u := by simp [dotProduct, point]
      rw [dot, smul_eq_mul] at hz
      have val : a ⬝ᵥ output (dropRow T s u) s h / a u = -output T s h u := by
        rw [div_eq_iff ha, neg_mul]
        exact eq_neg_of_add_eq_zero_left hz
      change output (dropRow T s u) s h -
        ((a ⬝ᵥ output (dropRow T s u) s h) / a u) • point F u = _
      rw [val, neg_smul, sub_neg_eq_add]
      exact (undo s u h).symm
    rw [← output_dot T s, ← eq]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (D.output_mem s h valid)
    rw [← hc, map_sum, sum_dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    have zero : L (D.factor j) ⬝ᵥ h s = 0 := by simpa [f, j.property] using hh j
    rw [map_smul, smul_dotProduct, zero, smul_zero]
  obtain ⟨D', slot', _⟩ := van.decompose
  exact ⟨D', slot'⟩

#print axioms drop_iff
end SliceCore
