module

public import PachSignedMix

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness
open Finset MeasureTheory
variable {d : ℕ}
local notation "ι" => Fin d
variable {R : Fin d → Set (V d)}

lemma nonempty_interior {K : Set (V d)} (hc : Convex ℝ K) (hp : 0 < volume.real K) :
    (interior K).Nonempty := by
  by_contra h
  have hz := hc.addHaar_frontier volume
  rw [frontier,Set.not_nonempty_iff_eq_empty.mp h,Set.sdiff_empty] at hz
  rw [Measure.real,measure_mono_null subset_closure hz,ENNReal.toReal_zero] at hp
  exact lt_irrefl _ hp

/-- Using weak separation on the signed mixtures avoids any compactness
assumption on the original sets. Positive symmetric cores will supply
strict signs on the actual centers. -/
lemma signed_separator (hd : 0 < d) (h : Independent R) (hc : ∀ i, Convex ℝ (R i))
    (hp : ∀ i, 0 < volume.real (R i)) (s : ι → Bool) :
    ∃ f : StrongDual ℝ (V d), f ≠ 0 ∧ ∀ i, ∀ x ∈ closure (R i), 0 ≤ polarity s i * f x := by
  have hi (i : ι) := nonempty_interior (hc i) (hp i)
  have hn (i : ι) := (hi i).mono interior_subset
  let j : ι := ⟨0,hd⟩
  have hfull : (interior (mixes s R)).Nonempty := by
    obtain ⟨x,hx⟩ := hi j
    let g (y : V d) := polarity s j • y
    have hg : Continuous g := by unfold g; fun_prop
    have hgg (y : V d) : g (g y) = y := by unfold g polarity; split <;> simp
    have hm : g ⁻¹' interior (R j) ⊆ mixes s R := by
      intro y hy
      have hy' := signed_mem hn s j (interior_subset (show g y ∈ interior (R j) from hy))
      change g (g y) ∈ mixes s R at hy'
      rwa [hgg] at hy'
    exact ⟨g x,interior_maximal hm (isOpen_interior.preimage hg) (by rw [Set.mem_preimage,hgg]; exact hx)⟩
  obtain ⟨f,hf,he⟩ := geometric_hahn_banach_of_nonempty_interior_point (mixes_convex s hc)
    (fun hz => h.zero_out s (interior_subset hz)) hfull
  refine ⟨-f,neg_ne_zero.mpr hf,fun i => ?_⟩
  have hclosed : IsClosed {y : V d | 0 ≤ polarity s i * (-f) y} :=
    isClosed_le continuous_const (by fun_prop)
  apply closure_minimal _ hclosed
  intro x hx
  have hx' := he _ (signed_mem hn s i hx)
  rw [map_smul,smul_eq_mul,map_zero] at hx'
  change 0 ≤ polarity s i * -f x
  rw [mul_neg]
  exact neg_nonneg.mpr hx'

/-- The symmetric core about `u`, translated back to the origin. -/
def core (C : Set (V d)) (u : V d) := {z | u+z ∈ C ∧ u-z ∈ C}

lemma core_compact {C : Set (V d)} (hc : IsCompact C) (u : V d) : IsCompact (core C u) := by
  exact ((Homeomorph.addLeft u).isClosedEmbedding.isCompact_preimage hc).inter_right
    (hc.isClosed.preimage (continuous_const.sub continuous_id))

lemma core_convex {C : Set (V d)} (hc : Convex ℝ C) (u : V d) : Convex ℝ (core C u) := by
  intro x hx y hy a b ha hb hab
  constructor
  · have h := hc hx.1 hy.1 ha hb hab
    rwa [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul] at h
  · have h := hc hx.2 hy.2 ha hb hab
    rwa [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul] at h

lemma core_bound {C : Set (V d)} {u : V d} {f : StrongDual ℝ (V d)} {a : ℝ}
    (ha : a = 1 ∨ a = -1) (h : ∀ x ∈ C, 0 ≤ a*f x) :
    ∀ z ∈ core C u, |f z| ≤ a * f u := by
  intro z hz
  have h₁ := h _ hz.1
  have h₂ := h _ hz.2
  rw [map_add] at h₁
  rw [map_sub] at h₂
  rcases ha with rfl|rfl <;> rw [abs_le] <;> constructor <;> linarith only [h₁,h₂]

lemma core_strict {C : Set (V d)} {u : V d} {f : StrongDual ℝ (V d)} {a : ℝ}
    (hf : f ≠ 0) (hp : 0 < volume.real (core C u)) (h : ∀ z ∈ core C u, |f z| ≤ a) :
    0 < a := by
  by_contra! ha
  have hne : LinearMap.ker f.toLinearMap ≠ ⊤ := by
    intro he
    apply hf
    ext x
    exact LinearMap.mem_ker.mp (show x ∈ LinearMap.ker f.toLinearMap by rw [he]; trivial)
  have hsub : core C u ⊆ (LinearMap.ker f.toLinearMap : Set (V d)) := fun x hx =>
    LinearMap.mem_ker.mpr (abs_nonpos_iff.mp ((h x hx).trans ha))
  rw [Measure.real,measure_mono_null hsub (Measure.addHaar_submodule volume _ hne),
    ENNReal.toReal_zero] at hp
  exact lt_irrefl _ hp

end PachSelection.OrthantWitness
