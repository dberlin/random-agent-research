module

public import FaceNeedleMass

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Localization
open MeasureTheory Set Real Needle
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The `s = 1/2` Brunn–Minkowski condition. The tests are arbitrary
positive-mass compact sets, not just convex compact sets. This formulation
is homogeneous in the measure and does not require measurability of an
arbitrary Minkowski sum. -/
def HalfConcave (μ : Measure Plane) : Prop :=
  ∀ A B C : Set Plane, IsCompact A → IsCompact B → IsCompact C →
    0 < μ.real A → 0 < μ.real B → ∀ a b : ℝ, 0 < a → 0 < b → a+b = 1 →
    (∀ x ∈ A, ∀ y ∈ B, a • x+b • y ∈ C) →
      a*√(μ.real A)+b*√(μ.real B) ≤ √(μ.real C)

def line (p q : Plane) (t : ℝ) : Plane := (1-t) • p+t • q

def density (a b t : ℝ) := (1-t)*a+t*b

def along (p q : Plane) (a b : ℝ) (g : Plane → ℝ) (t : ℝ) := density a b t*g (line p q t)

/-- The specialization of Fradelizi–Guédon in §4, Theorem [FG], of
arXiv:0807.0080 used here: dimension two, `s = 1/2`, one continuous
constraint, and the continuous affine functional `ν ↦ ∫ g dν`. The
finite measure in the statement is normalized by its total mass. At a
one-dimensional extremizer the concavity exponent is `s/(1-s)=1`, so
its density is affine. The segment parameter is on `[0,1]`, with endpoint
heights summing to two. Only domination of the given objective value is
used; we do not require a maximizer property against other competitors. -/
def FradeliziGuedon : Prop :=
  ∀ (K : Set Plane), IsCompact K → Convex ℝ K →
  ∀ (μ : Measure Plane) [IsFiniteMeasure μ], 0 < μ.real univ → μ Kᶜ = 0 → HalfConcave μ →
  ∀ f g : Plane → ℝ, ContinuousOn f K → ContinuousOn g K → 0 ≤ ∫ x, f x ∂μ →
    (∃ z ∈ K, 0 ≤ f z ∧ (∫ x, g x ∂μ)/μ.real univ ≤ g z) ∨
    (∃ p ∈ K, ∃ q ∈ K, p ≠ q ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = 2 ∧
      (∫ t in (0:ℝ)..1, along p q a b f t) = 0 ∧
      (∫ x, g x ∂μ)/μ.real univ ≤ ∫ t in (0:ℝ)..1, along p q a b g t)

/-- Full planar Brunn–Minkowski; the frozen section theorem proves the
convex-set case, which by itself is not the compact-set premise of FG. -/
def PlanarBrunn : Prop := HalfConcave (volume : Measure Plane)

lemma half_restrict (hb : PlanarBrunn) {K : Set Plane} (hk : IsCompact K) (hv : Convex ℝ K) :
    HalfConcave (volume.restrict K) := by
  intro A B C ha hB hc hp hq a b ha' hb' he hs
  have eq {X : Set Plane} (hx : IsCompact X) : (volume.restrict K).real X = volume.real (X ∩ K) := by
    rw [Measure.real,Measure.restrict_apply hx.measurableSet]; rfl
  rw [eq ha] at hp
  rw [eq hB] at hq
  rw [eq ha,eq hB,eq hc]
  exact hb _ _ _ (ha.inter hk) (hB.inter hk) (hc.inter hk) hp hq a b ha' hb' he
    (fun x hx y hy => ⟨hs x hx.1 y hy.1,hv hx.2 hy.2 ha'.le hb'.le he⟩)

lemma localize (fg : FradeliziGuedon) (bm : PlanarBrunn) {K : Set Plane} (hk : IsCompact K)
    (hv : Convex ℝ K) (hp : 0 < volume.real K) {f g : Plane → ℝ}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) (hm : 0 ≤ ∫ z in K, f z)
    (atoms : ∀ z ∈ K, 0 ≤ f z → g z ≤ 0)
    (segments : ∀ p ∈ K, ∀ q ∈ K, p ≠ q → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 2 →
      (∫ t in (0:ℝ)..1, along p q a b f t) = 0 → (∫ t in (0:ℝ)..1, along p q a b g t) ≤ 0) :
    (∫ z in K, g z) ≤ 0 := by
  let μ := (volume : Measure Plane).restrict K
  let : IsFiniteMeasure μ := ⟨by simp only [μ,Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  have hu : 0 < μ.real univ := by simpa only [μ,Measure.real,Measure.restrict_apply_univ] using hp
  have hz : μ Kᶜ = 0 := by rw [show μ = volume.restrict K from rfl,Measure.restrict_apply hk.measurableSet.compl,
    compl_inter_self,measure_empty]
  suffices h : (∫ z, g z ∂μ)/μ.real univ ≤ 0 by
    rw [div_le_iff₀ hu,zero_mul] at h; exact h
  rcases fg K hk hv μ hu hz (half_restrict bm hk hv) f g hf hg hm with
    ⟨z,hz,hf',hg'⟩|⟨p,hp',q,hq,hne,a,b,ha,hb,he,hm',hg'⟩
  · exact hg'.trans (atoms z hz hf')
  exact hg'.trans (segments p hp' q hq hne a b ha hb he hm')

def radius (z : Plane) := √(1+‖z‖^2)
def weight (z : Plane) := (radius z)⁻¹^3

def coordinate (L : Plane →L[ℝ] ℝ) (c : ℝ) (z : Plane) := (L z+c)/radius z

def moment (L : Plane →L[ℝ] ℝ) (c : ℝ) (z : Plane) := weight z*coordinate L c z

def loss (L : Plane →L[ℝ] ℝ) (c u : ℝ) (z : Plane) :=
  weight z*(4/9-(1/2+skew (u*coordinate L c z)))

lemma radius_pos (z : Plane) : 0 < radius z := by unfold radius; positivity
lemma weight_pos (z : Plane) : 0 < weight z := by unfold weight; exact pow_pos (inv_pos.mpr (radius_pos z)) _

lemma moment_cont (L : Plane →L[ℝ] ℝ) (c : ℝ) : Continuous (moment L c) := by
  have hr : Continuous radius := by unfold radius; fun_prop
  have hn (z : Plane) := (radius_pos z).ne'
  exact ((hr.inv₀ hn).pow 3).mul ((L.continuous.add continuous_const).div hr hn)

lemma loss_cont (L : Plane →L[ℝ] ℝ) (c u : ℝ) : Continuous (loss L c u) := by
  have hr : Continuous radius := by unfold radius; fun_prop
  have hn (z : Plane) := (radius_pos z).ne'
  have hc : Continuous (coordinate L c) := (L.continuous.add continuous_const).div hr hn
  have hs : Continuous skew := by unfold skew; fun_prop (disch := intros; positivity)
  exact ((hr.inv₀ hn).pow 3).mul
    (continuous_const.sub (continuous_const.add (hs.comp (continuous_const.mul hc))))

lemma atom {L : Plane →L[ℝ] ℝ} {c u : ℝ} (hu : 0 ≤ u) (z : Plane) (hf : 0 ≤ moment L c z) :
    loss L c u z ≤ 0 := by
  have h := nonneg_of_mul_nonneg_right hf (weight_pos z)
  exact mul_nonpos_of_nonneg_of_nonpos (weight_pos z).le (by linarith only [skew_nonneg (mul_nonneg hu h)])

end PachSelection.Orthant.Localization
