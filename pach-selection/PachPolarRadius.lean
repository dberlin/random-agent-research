module

public import PachPolarSlices

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection Finset Real Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace
variable {m : ℕ} {z z' : V (m+1)} {e : Frame z} {f : Frame z'}
  {L M : Change m} {C D : Cone m}
local notation "ι" => Fin (m+1)

/-- Cutting off even a single vertex strictly decreases volume: the
interior is dense in a full-dimensional simplex. -/
lemma contains_of_full_cut (L : Change m) (r : ℝ)
    (he : volume.real (intersect L r) = volume.real (simplex (shape L))) :
    simplex (shape L) ⊆ closedBall (0 : V m) r := by
  let S := simplex (shape L)
  let B := closedBall (0 : V m) r
  have hfin : volume S ≠ ⊤ := (shape_compact L).measure_lt_top.ne
  have hz : volume (S \ B) = 0 := by
    have h := measureReal_inter_add_sdiff (s := S) (μ := volume) (t := B) isClosed_closedBall.measurableSet hfin
    rw [Set.inter_comm,show volume.real (B ∩ S) = volume.real S from he] at h
    have h₀ : volume.real (S \ B) = 0 := by linarith only [h]
    exact (ENNReal.toReal_eq_zero_iff _).mp h₀ |>.resolve_right
      (ne_top_of_le_ne_top hfin (measure_mono Set.sdiff_subset))
  have hi : interior S ⊆ B := by
    intro x hx
    by_contra h
    have hp := (isOpen_interior.inter (show IsClosed B from isClosed_closedBall).isOpen_compl).measure_pos
      volume (show (interior S ∩ Bᶜ).Nonempty from ⟨x,hx,h⟩)
    have hsub : interior S ∩ Bᶜ ⊆ S \ B := fun _ hy => ⟨interior_subset hy.1,hy.2⟩
    exact hp.ne' (measure_mono_null hsub hz)
  have hc : Convex ℝ S := by unfold S; rw [simplex_hull]; exact convex_convexHull _ _
  have hn : (interior S).Nonempty := by
    by_contra hempty
    have hsub : S ⊆ frontier S := fun x hx => ⟨subset_closure hx,fun h => hempty ⟨x,h⟩⟩
    exact (ENNReal.toReal_pos_iff.mp (shape_positive L)).1.ne'
      (measure_mono_null hsub (hc.addHaar_frontier volume))
  exact (subset_closure.trans (hc.closure_interior_eq_closure_of_nonempty_interior hn).ge).trans
    (closure_minimal hi isClosed_closedBall)

lemma radius_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {P : ℝ → Prop} (hp : ∀ᵐ t ∂volume, P t) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, a < radius t ∧ radius t < b ∧ P t := by
  obtain ⟨r,hr,hr'⟩ := exists_between hab
  have hr₀ := ha.trans_lt hr
  let t := 1/√(1+r^2)
  have ht : t ∈ Set.Ioo (0:ℝ) 1 := by
    refine ⟨by unfold t; positivity,(div_lt_one (by positivity)).mpr ?_⟩
    exact (show (1:ℝ) = √1 by simp).trans_lt (sqrt_lt_sqrt zero_le_one (by nlinarith))
  have hs : t^2 = 1/(1+r^2) := by unfold t; rw [div_pow,one_pow,sq_sqrt (by positivity)]
  have he : radius t = r := by
    rw [radius,div_eq_iff ht.1.ne',← sq_eq_sq₀ (sqrt_nonneg _) (mul_pos hr₀ ht.1).le,
      sq_sqrt (by nlinarith [ht.1,ht.2]),mul_pow,hs]
    field_simp
    ring
  have hc : ContinuousAt radius t := by unfold radius; fun_prop (disch := exact ht.1.ne')
  have h : ∀ᶠ s in 𝓝 t, s ∈ Set.Ioo (0:ℝ) 1 ∧ radius s ∈ Set.Ioo a b :=
    Filter.Eventually.and (isOpen_Ioo.mem_nhds ht)
      (hc (isOpen_Ioo.mem_nhds (show radius t ∈ Set.Ioo a b by rw [he]; exact ⟨hr,hr'⟩)))
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨s,hs',hP⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (measure_ball_pos volume t hδ).ne'
    (ae_restrict_of_ae hp)
  exact ⟨s,(hd hs').1,(hd hs').2.1,(hd hs').2.2,hP⟩

/-- Equality in the angular comparison forces containment in every ball
that contains the regular comparison simplex. This uses only the weak
ball-intersection inequality, not its equality classification. -/
theorem equal_angle_radius (hm : 0 < m) (ft : 2 ≤ m → FejesToth m)
    (h : Chart C e L) (h' : Chart D f M) (hM : Regular (shape M))
    (hv : volume.real (simplex (shape L)) = volume.real (simplex (shape M)))
    (he : angle C = angle D) {R : ℝ} (hr : 0 ≤ R) (hb : ∀ i, ‖shape M i‖ ≤ R)
    (i : ι) : ‖shape L i‖ ≤ R := by
  obtain ⟨i₁,e₁⟩ := angle_formula h
  obtain ⟨i₂,e₂⟩ := angle_formula h'
  rw [e₁,e₂,div_left_inj₀ (ballKappa_pos (Nat.succ_pos m)).ne'] at he
  have hae := (integral_eq_iff_of_ae_le i₁ i₂ (Eventually.of_forall (slice_le hm ft hM hv))).mp he
  by_contra! hlt
  obtain ⟨t,ht,h₁,h₂,heq⟩ := radius_between hr hlt hae
  have hsub : simplex (shape M) ⊆ closedBall (0 : V m) (radius t) := by
    rw [simplex_hull]
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩
    rw [mem_closedBall,dist_zero_right]; exact (hb j).trans h₁.le
  have he' : volume.real (intersect L (radius t)) = volume.real (simplex (shape L)) := by
    rw [sliceMass,sliceMass,ite_eq_left ht,ite_eq_left ht,
      show intersect M (radius t) = simplex (shape M) from Set.inter_eq_right.mpr hsub] at heq
    rw [hv]; exact mul_left_cancel₀ (pow_ne_zero _ ht.1.ne') heq
  have hvtx : shape L i ∈ simplex (shape L) := by
    rw [simplex_hull]; exact subset_convexHull ℝ _ (Set.mem_range_self i)
  have h₃ := contains_of_full_cut _ _ he' hvtx
  rw [mem_closedBall,dist_zero_right] at h₃
  exact h₂.not_ge h₃

end PachSelection.PolarComparison
