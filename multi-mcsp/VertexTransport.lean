module

public import Address

@[expose] public section
noncomputable section
namespace Multi.OrderReversal
open Finset Classical

variable {V W : Type} {E : Finset (Finset V)}

/-- Transport the edges, retaining their identities rather than sorting the vertices. -/
def relabel (σ : V ≃ W) (E : Finset (Finset V)) : Finset (Finset W) :=
  E.image (fun e => e.image σ)

private theorem onSets (σ : V ≃ W) : Function.Injective (fun e : Finset V => e.image σ) := by
  intro e f eq
  have h := congrArg (fun a : Finset W => a.image σ.symm) eq
  simpa [image_image, Function.comp_def] using h

theorem relabel_injective (σ : V ≃ W) : Function.Injective (relabel σ) := by
  intro E F eq
  have h := congrArg (relabel σ.symm) eq
  simpa [relabel, image_image, Function.comp_def] using h

theorem relabel_card (σ : V ≃ W) (E : Finset (Finset V)) : (relabel σ E).card = E.card :=
  card_image_of_injective _ (onSets σ)

theorem relabel_simple (σ : V ≃ W) (simple : Graph E) : Graph (relabel σ E) := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  exact (card_image_of_injective f σ.injective).trans (simple f hf)

theorem relabel_degree [dv : DecidableEq V] [dw : DecidableEq W] (σ : V ≃ W)
    (E : Finset (Finset V)) (v : W) :
    #{e ∈ relabel σ E | v ∈ e} = #{e ∈ E | σ.symm v ∈ e} := by
  -- The two images in `relabel` use classical equality on the target.
  have ev : dv = fun x y => propDecidable (x = y) := Subsingleton.elim _ _
  have ew : dw = fun x y => propDecidable (x = y) := Subsingleton.elim _ _
  subst dv dw
  have eq : (relabel σ E).filter (v ∈ ·) = relabel σ (E.filter (σ.symm v ∈ ·)) := by
    unfold relabel
    rw [filter_image]
    congr 1
    ext e
    simp [← σ.eq_symm_apply]
  rw [eq, relabel_card]

private theorem takeCover (σ : V ≃ W) {C : Finset V} (h : Cover E C) :
    Cover (relabel σ E) (C.image σ) := by
  intro f hf
  obtain ⟨e,he,rfl⟩ := mem_image.mp hf
  obtain ⟨v,hv,hc⟩ := h e he
  exact ⟨σ v, mem_image_of_mem _ hv, mem_image_of_mem _ hc⟩

theorem relabel_cover (σ : V ≃ W) (k : ℕ) :
    (∃ C, Cover (relabel σ E) C ∧ C.card ≤ k) ↔ ∃ C, Cover E C ∧ C.card ≤ k := by
  constructor
  · rintro ⟨C,hc,le⟩
    refine ⟨C.image σ.symm, ?_, card_image_le.trans le⟩
    simpa [relabel, image_image, Function.comp_def] using takeCover σ.symm hc
  · rintro ⟨C,hc,le⟩
    exact ⟨C.image σ, takeCover σ hc, card_image_le.trans le⟩

/-- An exact minimum cover on any named vertex type gives the joint cost of the
actual Section 2 columns under every numbering, even for budgets below the base. -/
theorem relabel_joint {n t : ℕ} (hn : 2 ≤ n) (σ : V ≃ Fin n) (simple : Graph E)
    (price : ∀ k, (∃ C, Cover E C ∧ C.card ≤ k) ↔ t ≤ k) (s : ℕ) :
    Fits (targets (code n) (aux n) (relabel σ E)) s ↔ (aux n).card + E.card + t ≤ s := by
  rw [exact_cost (code_separates n) (relabel_simple σ simple) (aux_spec hn).1,
    relabel_card]
  constructor
  · rintro ⟨C,hc,hs⟩
    have lower := (price C.card).mp ((relabel_cover σ _).mp ⟨C,hc,le_rfl⟩)
    omega
  · intro hs
    obtain ⟨C,hc,hl⟩ := (relabel_cover σ t).mpr ((price t).mpr le_rfl)
    exact ⟨C,hc,by omega⟩

#check relabel_joint
#print axioms relabel_injective
#print axioms relabel_degree
#print axioms relabel_joint
end Multi.OrderReversal
