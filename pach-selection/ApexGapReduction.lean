module

public import ApexGapIntegral

@[expose] public section
noncomputable section
namespace PachSelection.ApexGap
open MeasureTheory Real Finset ApexSlope.Bary ApexProfile

variable {m k : ℕ}

def density (x : Chart k) := exp (∑ i, x i)

def weight (K : Set (Chart k)) := ∫ x in K, density x

/-- The standard Prékopa–Leindler inequality on Euclidean space. No endpoint
convention for a zeroth power of a vanishing function is needed. -/
def PrekopaLeindler (k : ℕ) : Prop := ∀ (f g h : EuclideanSpace ℝ (Fin k) → ℝ) (a b : ℝ),
  0 < a → a < 1 → 0 < b → b < 1 → a+b=1 →
  Measurable f → Measurable g → Measurable h →
  (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → (∀ x, 0 ≤ h x) →
  Integrable f → Integrable g → Integrable h →
  (∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) →
  (∫ x, f x) ^ a * (∫ y, g y) ^ b ≤ ∫ z, h z

def cut (K : Set (Chart k)) (u : EuclideanSpace ℝ (Fin k)) := K.indicator density (WithLp.ofLp u)

theorem cut_measurable {K : Set (Chart k)} (hK : IsClosed K) : Measurable (cut K) :=
  ((show Measurable (density (k := k)) by unfold density; fun_prop).indicator hK.measurableSet).comp
    (PiLp.volume_preserving_ofLp (Fin k)).measurable

theorem cut_nonneg (K : Set (Chart k)) (u : EuclideanSpace ℝ (Fin k)) : 0 ≤ cut K u :=
  Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _

theorem cut_integrable {K : Set (Chart k)} (hK : IsClosed K)
    (iK : IntegrableOn density K) : Integrable (cut K) := by
  have hp := PiLp.volume_preserving_ofLp (Fin k)
  have hi := (integrable_indicator_iff hK.measurableSet).mpr iK
  rw [← hp.map_eq] at hi
  exact hi.comp_measurable hp.measurable

theorem cut_weight {K : Set (Chart k)} (hK : IsClosed K) : (∫ u, cut K u) = weight K := by
  have e := (PiLp.volume_preserving_ofLp (Fin k)).integral_comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).toHomeomorph.measurableEmbedding
    (K.indicator density)
  rw [integral_indicator hK.measurableSet] at e
  exact e

theorem cut_mix {K L T : Set (Chart k)} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x ∈ K, ∀ y ∈ L, a • x + b • y ∈ T) (x y : EuclideanSpace ℝ (Fin k)) :
    cut K x ^ a * cut L y ^ b ≤ cut T (a • x + b • y) := by
  by_cases hx : WithLp.ofLp x ∈ K
  · by_cases hy : WithLp.ofLp y ∈ L
    · have ht : WithLp.ofLp (a • x + b • y) ∈ T := h _ hx _ hy
      unfold cut
      rw [Set.indicator_of_mem hx,Set.indicator_of_mem hy,Set.indicator_of_mem ht]
      change exp (∑ i, x i) ^ a * exp (∑ i, y i) ^ b ≤ exp (∑ i, (a*x i + b*y i))
      rw [← exp_mul,← exp_mul,← exp_add,Finset.sum_add_distrib,← Finset.mul_sum,
        ← Finset.mul_sum,mul_comm _ a,mul_comm _ b]
    · have e : cut L y = 0 := Set.indicator_of_notMem hy _
      rw [e,zero_rpow hb.ne',mul_zero]
      exact cut_nonneg _ _
  · have e : cut K x = 0 := Set.indicator_of_notMem hx _
    rw [e,zero_rpow ha.ne',zero_mul]
    exact cut_nonneg _ _

theorem weightedBrunn (pl : PrekopaLeindler k) (K L T : Set (Chart k)) (a b : ℝ)
    (hK : IsClosed K) (hL : IsClosed L) (hT : IsClosed T)
    (iK : IntegrableOn density K) (iL : IntegrableOn density L) (iT : IntegrableOn density T)
    (pK : 0 < weight K) (pL : 0 < weight L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (sub : ∀ x ∈ K, ∀ y ∈ L, a • x + b • y ∈ T) :
    a * log (weight K) + b * log (weight L) ≤ log (weight T) := by
  rcases ha.eq_or_lt with ea|pa
  · have eb : b = 1 := by linarith
    subst a b
    have s : L ⊆ T := by
      obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr (show K ≠ ∅ from by
        rintro rfl; simp [weight] at pK)
      intro y hy
      simpa using sub x hx y hy
    simpa [weight] using log_le_log pL (setIntegral_mono_set iT
      (ae_of_all _ fun _ => (exp_pos _).le) (Filter.Eventually.of_forall s))
  rcases hb.eq_or_lt with eb|pb
  · have ea : a = 1 := by linarith
    subst a b
    have s : K ⊆ T := by
      obtain ⟨y,hy⟩ := Set.nonempty_iff_ne_empty.mpr (show L ≠ ∅ from by
        rintro rfl; simp [weight] at pL)
      intro x hx
      simpa using sub x hx y hy
    simpa [weight] using log_le_log pK (setIntegral_mono_set iT
      (ae_of_all _ fun _ => (exp_pos _).le) (Filter.Eventually.of_forall s))
  have r := pl (cut K) (cut L) (cut T) a b pa (by linarith) pb (by linarith) hab
    (cut_measurable hK) (cut_measurable hL) (cut_measurable hT)
    (cut_nonneg _) (cut_nonneg _) (cut_nonneg _)
    (cut_integrable hK iK) (cut_integrable hL iL) (cut_integrable hT iT) (cut_mix pa pb sub)
  rw [cut_weight hK,cut_weight hL,cut_weight hT] at r
  have s := log_le_log (mul_pos (rpow_pos_of_pos pK a) (rpow_pos_of_pos pL b)) r
  rwa [log_mul (rpow_pos_of_pos pK a).ne' (rpow_pos_of_pos pL b).ne',log_rpow pK,log_rpow pL] at s

theorem concavity (hm : 0 < m) (h : PrekopaLeindler (m+1)) : Concavity m := by
  intro X Y hy _
  let K := fun t : ℝ => logs m (t*X) (t*Y)
  have p (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < weight (K t) := by
    have le : exp (t*Y) < 2 := by
      rcases le_total Y 0 with l|l
      · have := exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 l)
        rw [exp_zero] at this
        linarith
      · exact (exp_le_exp.mpr (mul_le_of_le_one_left l ht.2)).trans_lt hy
    have hp := overlap_pos hm (t*X) (t*Y) le
    rw [overlap_integral hm] at hp
    exact pos_of_mul_pos_right hp (constant_pos m).le
  have e (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      log (overlap m (t*X) (t*Y)) = log (constant m) + log (weight (K t)) := by
    rw [overlap_integral hm]
    exact log_mul (constant_pos m).ne' (p t ht).ne'
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy' a b ha hb hab
  have ht := convex_Icc (𝕜 := ℝ) (0:ℝ) 1 hx hy' ha hb hab
  have sub : ∀ u ∈ K x, ∀ v ∈ K y, a • u + b • v ∈ K (a • x + b • y) := by
    intro u hu v hv
    simpa only [K,smul_eq_mul,add_mul,mul_assoc] using log_mix ha hb hab hu hv
  have r := weightedBrunn h (K x) (K y) (K (a • x + b • y)) a b (logs_closed _ _ _) (logs_closed _ _ _)
    (logs_closed _ _ _)
    (log_integrable hm _ _) (log_integrable hm _ _) (log_integrable hm _ _)
    (p x hx) (p y hy') ha hb hab sub
  dsimp only
  rw [e x hx,e y hy',e _ ht]
  simp only [smul_eq_mul] at r ⊢
  linarith only [r,congrArg (· * log (constant m)) hab]

#check weightedBrunn
#print axioms weightedBrunn
#check concavity
#print axioms concavity

end PachSelection.ApexGap
