module

public import LogFibers

@[expose] public section
noncomputable section
namespace PachSelection.LogLift
open ApexSlope.Bary MeasureTheory Module
variable {k n : ℕ} {K L T : Set (Chart k)}

abbrev Space (k n : ℕ) := WithLp 2 (Fiber k × Fiber n)

def unpack (k n : ℕ) : Space k n ≃L[ℝ] Chart k × Fiber n :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Fiber k) (Fiber n)).trans
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).prodCongr
      (ContinuousLinearEquiv.refl ℝ (Fiber n)))

lemma dimension (k : ℕ) (hn : 0 < n) : 0 < finrank ℝ (Space k n) := by
  rw [(WithLp.linearEquiv 2 ℝ (Fiber k × Fiber n)).finrank_eq,finrank_prod,
    finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  omega

lemma preserves (k n : ℕ) : MeasurePreserving (unpack k n) volume (volume.prod volume) := by
  have h := (PiLp.volume_preserving_ofLp (Fin k)).prod (MeasurePreserving.id (volume : Measure (Fiber n)))
  rw [← Measure.volume_eq_prod (Fiber k) (Fiber n)] at h
  exact h.comp (WithLp.volume_preserving_ofLp (Fiber k) (Fiber n))

def region (K : Set (Chart k)) (n : ℕ) := unpack k n ⁻¹' body K n

lemma region_compact (h : IsClosed K) (n : ℕ) : IsCompact (region K n) :=
  (unpack k n).toHomeomorph.isClosedEmbedding.isCompact_preimage (body_compact h n)

lemma region_convex (h : Convex ℝ K) (n : ℕ) : Convex ℝ (region K n) := by
  intro x hx y hy a b ha hb hab
  rw [region,Set.mem_preimage,map_add,map_smul,map_smul]
  exact body_convex h n hx hy ha hb hab

lemma region_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (sub : ∀ x ∈ K, ∀ y ∈ L, a • x+b • y ∈ T) (n : ℕ) :
    ∀ x ∈ region K n, ∀ y ∈ region L n, a • x+b • y ∈ region T n := by
  intro x hx y hy
  rw [region,Set.mem_preimage,map_add,map_smul,map_smul]
  exact body_mix ha hb hab sub n _ hx _ hy

lemma region_volume (h : IsClosed K) (hn : 0 < n) :
    volume.real (region K n) = ballKappa n * trunc K n := by
  rw [region,(preserves k n).measureReal_preimage (body_compact h n).measurableSet.nullMeasurableSet,
    body_volume h hn]

end PachSelection.LogLift
