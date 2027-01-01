module

public import Mathlib

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set Filter Topology Real

/-- Height profiles of total mass one are bounded by two. Keep the
normalization separate so the product-topology compactness is elementary. -/
def profiles := {f : ℝ → ℝ | (∀ x, f x ∈ Icc (0:ℝ) 2) ∧ (∀ x, x ∉ Icc (0:ℝ) 1 → f x = 0) ∧
    ConcaveOn ℝ (Icc (0:ℝ) 1) f}

abbrev Profile := ↥profiles

lemma closed_concave : IsClosed {f : ℝ → ℝ | ConcaveOn ℝ (Icc (0:ℝ) 1) f} := by
  have he : {f : ℝ → ℝ | ConcaveOn ℝ (Icc (0:ℝ) 1) f} =
      {f : ℝ → ℝ | ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
        a*f x+b*f y ≤ f (a*x+b*y)} := by
    ext f
    exact ⟨fun h => h.2,fun h => ⟨convex_Icc _ _,h⟩⟩
  rw [he]
  simp only [ofPred_forall]
  repeat' (apply isClosed_iInter; intro)
  apply isClosed_le <;> fun_prop

lemma profiles_compact : IsCompact profiles := by
  have h₁ : IsCompact {f : ℝ → ℝ | ∀ x, f x ∈ Icc (0:ℝ) 2} := by
    simpa only [Set.pi,mem_univ,forall_const] using
      (isCompact_univ_pi (fun _ : ℝ => isCompact_Icc (a := (0:ℝ)) (b := 2)))
  have h₂ : IsClosed {f : ℝ → ℝ | ∀ x, x ∉ Icc (0:ℝ) 1 → f x = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq (continuous_apply x) continuous_const
  exact h₁.inter_right (h₂.inter closed_concave)

instance : CompactSpace Profile := isCompact_iff_compactSpace.mp profiles_compact

lemma profile_inside (w : Profile) : ContinuousOn w.val (Ioo 0 1) := by
  simpa only [interior_Icc] using w.property.2.2.continuousOn_interior

lemma profile_rat_injective : Function.Injective (fun w : Profile => fun q : ℚ => w.val q) := by
  intro u v he
  have hr (q : ℚ) : u.val q = v.val q := congrFun he q
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · rcases hx.1.eq_or_lt with hx₀|hx₀
    · rw [← hx₀]; simpa using hr 0
    rcases hx.2.eq_or_lt with hx₁|hx₁
    · rw [hx₁]; simpa using hr 1
    have hm := isOpen_Ioo.mem_nhds (show x ∈ Ioo (0:ℝ) 1 from ⟨hx₀,hx₁⟩)
    have hu := (profile_inside u).continuousAt hm
    have hv := (profile_inside v).continuousAt hm
    by_contra hne
    have Ho : ∀ᶠ t in 𝓝 x, u.val t ≠ v.val t :=
      (hu.tendsto.prodMk_nhds hv.tendsto).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne)
    obtain ⟨q,hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open
      (isOpen_interior (s := {t | u.val t ≠ v.val t})) ⟨x,mem_interior_iff_mem_nhds.mpr Ho⟩
    exact (show u.val q ≠ v.val q from interior_subset hq) (hr q)
  rw [u.property.2.1 _ hx,v.property.2.1 _ hx]

instance : FirstCountableTopology Profile := by
  have hc : Continuous (fun w : Profile => fun q : ℚ => w.val q) :=
    continuous_pi fun q => (continuous_apply _).comp continuous_subtype_val
  exact (hc.isClosedEmbedding profile_rat_injective).isEmbedding.firstCountableTopology

end PachSelection.Orthant.NeedleSelection
