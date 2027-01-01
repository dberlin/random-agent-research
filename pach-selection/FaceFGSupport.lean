module

public import FaceFGLine

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open MeasureTheory Set Real Metric
open scoped RealInnerProductSpace

variable {K : Set Plane} {p : Law}

lemma law_comparison (hp : p ∈ family K) (g h d : Test) (ε c : ℝ)
    (hs : ∀ x ∈ K, g x-h x ≤ ε+c*d x) : p g-p h ≤ ε+c*p d := by
  have hc : IsClosed {m : Law | m g-m h ≤ ε+c*m d} := isClosed_le
    ((continuous_apply g).sub (continuous_apply h))
    (continuous_const.add (continuous_const.mul (continuous_apply d)))
  refine closure_minimal ?_ hc hp
  rintro _ ⟨B,rfl⟩
  have hi (f : Test) := f.continuous.continuousOn.integrableOn_compact B.compact (μ := volume)
  have he : (∫ x in B.domain, g x-h x) ≤ ∫ x in B.domain, ε+c*d x := by
    apply setIntegral_mono_on ((hi g).sub (hi h))
      ((integrableOn_const B.compact.measure_lt_top.ne).add ((hi d).const_mul c)) B.compact.measurableSet
    exact fun x hx => hs x (B.inside hx)
  rw [integral_sub (hi g) (hi h),integral_add (integrableOn_const B.compact.measure_lt_top.ne)
    ((hi d).const_mul c),integral_const_mul,setIntegral_const,smul_eq_mul] at he
  change B.law g-B.law h ≤ ε+c*B.law d
  unfold Body.law
  have ha := B.pos
  field_simp
  linarith only [he]

lemma law_support_le (hk : IsCompact K) (hp : p ∈ family K) (g h d : Test)
    (hn : ∀ x, 0 ≤ d x) (hd : p d = 0) (hs : ∀ x ∈ K, d x = 0 → g x ≤ h x) : p g ≤ p h := by
  by_contra! he
  let ε := (p g-p h)/2
  have hε : 0 < ε := by unfold ε; linarith only [he]
  let V := {x : Plane | ε ≤ g x-h x}
  have hv : IsCompact (K ∩ V) := hk.inter_right (isClosed_le continuous_const
    (g.continuous.sub h.continuous))
  obtain ⟨c,hc⟩ : ∃ c : ℝ, ∀ x ∈ K, g x-h x ≤ ε+c*d x := by
    rcases (K ∩ V).eq_empty_or_nonempty with hh|hh
    · refine ⟨0,fun x hx => ?_⟩
      have ht : g x-h x < ε := not_le.mp fun hl => Set.notMem_empty x (hh ▸ (show x ∈ K ∩ V from ⟨hx,hl⟩))
      simpa using ht.le
    obtain ⟨z,hz,hmin⟩ := hv.exists_isMinOn hh d.continuous.continuousOn
    have hz' : 0 < d z := (hn z).lt_of_ne (fun heq => by
      have h₀ : ε ≤ g z-h z := hz.2
      linarith only [hs z hz.1 heq.symm,h₀,hε])
    obtain ⟨m,hm⟩ := hk.bddAbove_image (g.continuous.sub h.continuous).continuousOn
    have h₀ : ε ≤ g z-h z := hz.2
    have hm' : 0 ≤ m := hε.le.trans (h₀.trans (hm (mem_image_of_mem _ hz.1)))
    refine ⟨m/d z,fun x hx => ?_⟩
    rcases lt_or_ge (g x-h x) ε with ht|ht
    · exact ht.le.trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg hm' hz'.le) (hn x)))
    have hx' : d z ≤ d x := hmin ⟨hx,ht⟩
    have h₁ := mul_le_mul_of_nonneg_left hx' (div_nonneg hm' hz'.le)
    rw [div_mul_cancel₀ _ hz'.ne'] at h₁
    exact (show g x-h x ≤ m from hm (mem_image_of_mem _ hx)).trans
      (h₁.trans (le_add_of_nonneg_left hε.le))
  have h := law_comparison hp g h d ε c hc
  rw [hd,mul_zero,add_zero] at h
  unfold ε at h
  linarith only [he,h]

lemma on_line (hk : IsCompact K) (hp : p ∈ family K) {z n : Plane}
    (hd : p (deviation z n) = 0) {g h : Test} (he : ∀ x ∈ K, ⟪n,x-z⟫ = 0 → g x = h x) : p g = p h := by
  exact le_antisymm (law_support_le hk hp g h _ (fun _ => abs_nonneg _) hd
    (fun x hx hu => (he x hx (abs_eq_zero.mp hu)).le))
    (law_support_le hk hp h g _ (fun _ => abs_nonneg _) hd
      (fun x hx hu => (he x hx (abs_eq_zero.mp hu)).ge))

end PachSelection.Orthant.NeedleSelection
