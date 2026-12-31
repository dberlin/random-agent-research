module

public import PachPolarCoordinates
import all PachPolar

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection Finset Real Metric MeasureTheory
open scoped RealInnerProductSpace Pointwise
variable {m : ℕ} {z : V (m+1)} {e : Frame z} {L : Change m} {C : Cone m}
local notation "ι" => Fin (m+1)

lemma shape_compact (L : Change m) : IsCompact (simplex (shape L)) := by
  rw [simplex_hull]; exact (Set.finite_range _).isCompact_convexHull ℝ

lemma shape_zero (L : Change m) : 0 ∈ simplex (shape L) := by
  rw [shape_image]
  exact ⟨0,interior_subset (model_interior m),map_zero L⟩

lemma base_axis (e : Frame z) (L : Change m) : z ∈ base e L :=
  ⟨0,shape_zero L,by change z + embed e 0 = z; rw [embed_zero,add_zero]⟩

lemma base_compact (e : Frame z) (L : Change m) : IsCompact (base e L) :=
  (shape_compact L).image (continuous_const.add (continuous_subtype_val.comp e.continuous))

/-- Height zero is impossible away from the origin: it would make the
height-one section unbounded. -/
lemma zero_height (hs : unitSection z C = base e L) {u : V (m+1)} (hu : u ∈ C)
    (h : ⟪z,u⟫ = 0) : u = 0 := by
  by_contra hne
  have hz : z ∈ unitSection z C := hs.symm ▸ base_axis e L
  obtain ⟨B,hB⟩ := (base_compact e L).isBounded.subset_closedBall z
  let t := (|B|+1)/‖u‖
  have hn := norm_pos_iff.mpr hne
  have ht : 0 < t := by unfold t; positivity
  have hx : z+t • u ∈ base e L := by
    rw [← hs]
    exact ⟨C.add_mem hz.1 (C.smul_mem ht.le hu),by rw [inner_add_right,hz.2,real_inner_smul_right,
      h,mul_zero,add_zero]⟩
  have hle := hB hx
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
    show t*‖u‖ = |B|+1 from div_mul_cancel₀ _ hn.ne'] at hle
  linarith [le_abs_self B]

/-- A paired chart supplies the nonnegative height statement as well as
the exact section, for the original cone or for its positive dual. -/
structure Chart (C : Cone m) (e : Frame z) (L : Change m) : Prop where
  unit : ‖z‖ = 1
  section_eq : unitSection z C = base e L
  nonneg : ∀ u ∈ C, 0 ≤ ⟪z,u⟫

lemma paired_charts (hz : ‖z‖ = 1) (h : unitSection z C = base e L)
    (hd : unitSection z (dual C) = base e (opposite L)) :
    Chart C e L ∧ Chart (dual C) e (opposite L) := by
  have hp : z ∈ C := (show z ∈ unitSection z C from h.symm ▸ base_axis e L).1
  have hp' : z ∈ dual C := (show z ∈ unitSection z (dual C) from hd.symm ▸ base_axis e _).1
  exact ⟨⟨hz,h,fun u hu => by rw [real_inner_comm]; exact PointedCone.mem_dual.mp hp' hu⟩,
    ⟨hz,hd,fun _ hu => PointedCone.mem_dual.mp hu hp⟩⟩

def clipped (C : Cone m) := closedBall (0 : V (m+1)) 1 ∩ (C : Set (V (m+1)))

def angle (C : Cone m) := volume.real (clipped C)/ballKappa (m+1)

lemma Chart.clipped_compact (h : Chart C e L) : IsCompact (clipped C) := by
  let S := Set.Icc (0:ℝ) 1 ×ˢ base e L
  have hS : IsCompact S := isCompact_Icc.prod (base_compact e L)
  have he : clipped C = closedBall 0 1 ∩ (fun p : ℝ × V (m+1) => p.1 • p.2) '' S := by
    ext u
    apply and_congr_right
    intro hu
    constructor
    · intro hx
      have ht := h.nonneg u hx
      rcases ht.eq_or_lt with ht|ht
      · rw [zero_height h.section_eq hx ht.symm]
        exact ⟨(0,z),⟨⟨le_rfl,zero_le_one⟩,base_axis e L⟩,zero_smul _ _⟩
      have hle : ⟪z,u⟫ ≤ 1 := by
        rw [mem_closedBall,dist_zero_right] at hu
        exact (real_inner_le_norm z u).trans (by rw [h.unit,one_mul]; exact hu)
      have hb : ⟪z,u⟫⁻¹ • u ∈ base e L := by
        rw [← h.section_eq]
        exact ⟨C.smul_mem (inv_pos.mpr ht).le hx,by rw [real_inner_smul_right,inv_mul_cancel₀ ht.ne']⟩
      exact ⟨(⟪z,u⟫,⟪z,u⟫⁻¹ • u),⟨⟨ht.le,hle⟩,hb⟩,smul_inv_smul₀ ht.ne' u⟩
    · rintro ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
      have hb : x ∈ unitSection z C := h.section_eq.symm ▸ hx
      exact C.smul_mem ht.1 hb.1
  rw [he]
  exact (hS.image (continuous_fst.smul continuous_snd)).inter_left isClosed_closedBall

lemma Chart.slice_positive (h : Chart C e L) {t : ℝ} (ht : 0 < t) :
    slice e (C : Set (V (m+1))) t = t • simplex (shape L) := by
  ext x
  constructor
  · intro hx
    have hb : t⁻¹ • plane e t x ∈ base e L := by
      rw [← h.section_eq]
      exact ⟨C.smul_mem (inv_pos.mpr ht).le hx,by rw [real_inner_smul_right,plane_inner e h.unit,
        inv_mul_cancel₀ ht.ne']⟩
    obtain ⟨y,hy,he⟩ := hb
    rw [plane,smul_add,inv_smul_smul₀ ht.ne',add_right_inj,← embed_smul] at he
    exact ⟨y,hy,by rw [embed_injective e he]; exact smul_inv_smul₀ ht.ne' x⟩
  · rintro ⟨y,hy,rfl⟩
    have hb : z+embed e y ∈ unitSection z C := by rw [h.section_eq]; exact ⟨y,hy,rfl⟩
    change t • z+embed e (t • y) ∈ C
    rw [embed_smul,← smul_add]
    exact C.smul_mem ht.le hb.1

end PachSelection.PolarComparison
