module

public import FaceFGProfileIntegral

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set Filter Topology Real

def sliceLine (a b t : ℝ) := (1-t)*a+t*b

def lower (w : Profile) (a b t : ℝ) := min (w.val t) (max 0 (sliceLine a b t))

def upper (w : Profile) (a b t : ℝ) := w.val t-lower w a b t

variable (w : Profile) {a b : ℝ}

lemma lower_nonneg (a b t : ℝ) : 0 ≤ lower w a b t := le_min (w.property.1 t).1 (le_max_left _ _)
lemma upper_nonneg (a b t : ℝ) : 0 ≤ upper w a b t := sub_nonneg.mpr (min_le_left _ _)

lemma lower_cont (a b : ℝ) : ContinuousOn (lower w a b) (Ioo 0 1) :=
  (profile_inside w).inf (show ContinuousOn (fun t => max 0 (sliceLine a b t)) (Ioo 0 1) by
    unfold sliceLine; fun_prop)

lemma upper_cont (a b : ℝ) : ContinuousOn (upper w a b) (Ioo 0 1) :=
  (profile_inside w).sub (lower_cont w a b)

lemma lower_zero (a b : ℝ) {t : ℝ} (ht : t ∉ Icc (0:ℝ) 1) : lower w a b t = 0 := by
  rw [lower,w.property.2.1 t ht,min_eq_left (le_max_left _ _)]

lemma upper_zero (a b : ℝ) {t : ℝ} (ht : t ∉ Icc (0:ℝ) 1) : upper w a b t = 0 := by
  rw [upper,w.property.2.1 t ht,lower_zero w a b ht,sub_zero]

lemma slice_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ sliceLine a b t := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb)

lemma lower_eq (ha : 0 ≤ a) (hb : 0 ≤ b) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    lower w a b t = min (w.val t) (sliceLine a b t) := by rw [lower,max_eq_right (slice_nonneg ha hb ht)]

lemma slice_affine (a b x y u v : ℝ) (huv : u+v = 1) :
    sliceLine a b (u*x+v*y) = u*sliceLine a b x+v*sliceLine a b y := by
  unfold sliceLine; linarith only [congrArg (· * a) huv]

lemma lower_concave (ha : 0 ≤ a) (hb : 0 ≤ b) : ConcaveOn ℝ (Icc (0:ℝ) 1) (lower w a b) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy u v hu hv huv
  have ht := (convex_Icc (0:ℝ) 1) hx hy hu hv huv
  have hh := w.property.2.2.2 hx hy hu hv huv
  rw [lower_eq w ha hb ht,lower_eq w ha hb hx,lower_eq w ha hb hy]
  simp only [smul_eq_mul] at hh ⊢
  rw [slice_affine a b x y u v huv]
  exact le_min ((add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hv)).trans hh)
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hu)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hv))

lemma upper_pos_eq (ha : 0 ≤ a) (hb : 0 ≤ b) {x : ℝ} (hx : 0 < upper w a b x) :
    x ∈ Icc (0:ℝ) 1 ∧ upper w a b x = w.val x-sliceLine a b x := by
  have ht : x ∈ Icc (0:ℝ) 1 := by_contra fun h => hx.ne' (upper_zero w _ _ h)
  refine ⟨ht,?_⟩
  rw [upper,lower_eq w ha hb ht] at hx ⊢
  rcases le_total (sliceLine a b x) (w.val x) with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h,sub_self] at hx
  exact (lt_irrefl _ hx).elim

lemma upper_chord (ha : 0 ≤ a) (hb : 0 ≤ b) {x y u v : ℝ} (hx : 0 < upper w a b x)
    (hy : 0 < upper w a b y) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v = 1) :
    u*upper w a b x+v*upper w a b y ≤ upper w a b (u*x+v*y) := by
  obtain ⟨hx',ex⟩ := upper_pos_eq w ha hb hx
  obtain ⟨hy',ey⟩ := upper_pos_eq w ha hb hy
  have ht := (convex_Icc (0:ℝ) 1) hx' hy' hu hv huv
  have hh := w.property.2.2.2 hx' hy' hu hv huv
  simp only [smul_eq_mul] at ht hh
  rw [ex,ey,upper,lower_eq w ha hb ht]
  have hl := min_le_right (w.val (u*x+v*y)) (sliceLine a b (u*x+v*y))
  linarith only [hh,hl,slice_affine a b x y u v huv]

end PachSelection.Orthant.NeedleSelection
