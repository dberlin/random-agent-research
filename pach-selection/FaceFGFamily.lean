module

public import FaceFGExtreme

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open MeasureTheory Set Real

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Test := C(Plane,ℝ)
abbrev Law := Test → ℝ

structure Body (K : Set Plane) where
  domain : Set Plane
  compact : IsCompact domain
  convex : Convex ℝ domain
  inside : domain ⊆ K
  pos : 0 < volume.real domain

variable {K : Set Plane}

def Body.law (B : Body K) : Law := fun f => (∫ x in B.domain, f x)/volume.real B.domain

def family (K : Set Plane) : Set Law := closure (range (Body.law (K := K)))

lemma Body.mem (B : Body K) : B.law ∈ family K := subset_closure (mem_range_self B)

lemma Body.bound (B : Body K) (f : Test) {c : ℝ} (h : ∀ x ∈ K, |f x| ≤ c) : |B.law f| ≤ c := by
  have hi : IntegrableOn f B.domain volume := f.continuous.continuousOn.integrableOn_compact B.compact
  have hn : IntegrableOn (fun _ : Plane => c) B.domain volume := integrableOn_const B.compact.measure_lt_top.ne
  have hp : (∫ x in B.domain, |f x|) ≤ (∫ _ in B.domain, c) :=
    setIntegral_mono_on hi.abs hn B.compact.measurableSet (fun x hx => h x (B.inside hx))
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hp
  rw [Body.law,abs_div,abs_of_pos B.pos,div_le_iff₀ B.pos]
  exact abs_integral_le_integral_abs.trans hp

lemma family_compact (hk : IsCompact K) : IsCompact (family K) := by
  have h (f : Test) : ∃ c : ℝ, ∀ x ∈ K, |f x| ≤ c := by
    obtain ⟨c,hc⟩ := hk.bddAbove_image f.continuous.abs.continuousOn
    exact ⟨c,fun x hx => hc (mem_image_of_mem _ hx)⟩
  choose c hc using h
  have hs : range (Body.law (K := K)) ⊆ univ.pi (fun f => Icc (-c f) (c f)) := by
    rintro _ ⟨B,rfl⟩ f _
    exact abs_le.mp (B.bound f (hc f))
  have ht := isCompact_univ_pi (fun f => isCompact_Icc (a := -c f) (b := c f))
  exact ht.of_isClosed_subset isClosed_closure (closure_minimal hs ht.isClosed)

lemma Body.integral_extreme (hk : IsCompact K) (B : Body K) (f g : Test)
    (hf : 0 ≤ ∫ x in B.domain, f x) :
    ∃ p ∈ (feasible (family K) f).extremePoints ℝ, B.law g ≤ p g :=
  extreme_max (family_compact hk) f g B.mem (div_nonneg hf B.pos.le)

end PachSelection.Orthant.NeedleSelection
