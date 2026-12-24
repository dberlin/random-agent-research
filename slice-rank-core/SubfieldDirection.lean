module

public import AvoidDirections
public import MatrixTest

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module

/-- A common direction over the infinite subfield escapes all the small column
spaces, with the specified coordinate normalized to one. -/
theorem escape_columns {V F J : Type} [Field F] [Fintype V] [Finite J]
    (B : Subfield F) [Infinite B] (X : Finset V) (u : V) (hu : u ∈ X)
    (W : J → Submodule F (V → F)) (small : ∀ j, finrank F (W j) < X.card) :
    ∃ a : V → F, (∀ v, a v ∈ B) ∧ a u = 1 ∧ (∀ v ∉ X, a v = 0) ∧ ∀ j, a ∉ W j := by
  let _ := Fintype.ofFinite J
  have missing (j : J) : ∃ z ∈ X, Pi.single z (1 : F) ∉ W j := by
    by_contra! h
    have li := (Pi.linearIndependent_single_one V F).comp (Subtype.val : X → V)
      Subtype.val_injective
    apply (small j).not_ge
    rw [← Fintype.card_coe, ← finrank_span_eq_card li]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨z, rfl⟩
    exact h z z.property
  have pivot (j : J) : ∃ z ∈ X, ∀ w : F, (fun v => if v = z then w else 0) ∈ W j →
      w ∈ (⊥ : Submodule F F) := by
    obtain ⟨z, hz, miss⟩ := missing j
    refine ⟨z, hz, fun w hw => ?_⟩
    rw [Submodule.mem_bot]
    by_contra nw
    apply miss
    rw [show (Pi.single z 1 : V → F) = fun v => if v = z then 1 else 0 from
      funext fun v => Pi.single_apply z (1 : F) v]
    simpa [Pi.smul_def, mul_ite, nw] using (W j).smul_mem w⁻¹ hw
  obtain ⟨a, ha, out, nz, safe⟩ := avoid_directions B X ⟨u, hu⟩ W (fun _ => ⊥) pivot
    (fun j f hf => by
      have h : f = 0 := funext fun v => (Submodule.mem_bot F).mp (hf v)
      rw [h]
      exact (W j).zero_mem)
  refine ⟨fun v => a v * (a u)⁻¹, fun v => B.mul_mem (ha v) (B.inv_mem (ha u)),
    mul_inv_cancel₀ (nz u hu), fun v hv => by simp [out v hv], fun j hj => ?_⟩
  exact inv_ne_zero (nz u hu) ((Submodule.mem_bot F).mp (safe j (a u)⁻¹ hj))

/-- A finite subfamily of the given functionals has the same common kernel. -/
theorem finite_detection {V F : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (P : Dual F V → Prop) :
    ∃ S : Finset (Dual F V), (∀ f ∈ S, P f) ∧ ∀ v : V, (∀ f ∈ S, f v = 0) →
      ∀ f, P f → f v = 0 := by
  obtain ⟨S, sub, spans⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := F)
    {f | P f}).mp Submodule.FG.of_finite
  refine ⟨S, fun _ hf => sub hf, fun v hv f hf => ?_⟩
  have h : Submodule.span F {f | P f} ≤ LinearMap.ker (Dual.eval F V v) := by
    rw [spans]
    exact Submodule.span_le.mpr fun g hg => hv g hg
  exact h (Submodule.subset_span hf)

#check escape_columns
#print axioms escape_columns
#check finite_detection
#print axioms finite_detection
end SliceCore.Block
