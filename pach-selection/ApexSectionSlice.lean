module

public import ApexSection

@[expose] public section
noncomputable section
namespace PachSelection.ApexSection
open MeasureTheory Real Finset Module ApexSlope.Bary ApexProfile
open scoped RealInnerProductSpace Classical Pointwise

variable {m : ℕ}

def bary (m : ℕ) := {c : Chart (m+1) | (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1}

def simplex (v : Fin (m+1) → V m) := (fun c : Chart (m+1) => ∑ i, c i • v i) '' bary m

def shifted (v : Fin (m+1) → V m) (a : V m) (t : ℝ) := fun i => (1-t) • a + t • v i

theorem shifted_sum (v : Fin (m+1) → V m) (a : V m) (t : ℝ) {c : Chart (m+1)}
    (h : c ∈ bary m) : (∑ i, c i • shifted v a t i) = (1-t) • a + t • (∑ i, c i • v i) := by
  simp only [shifted,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,h.2,one_smul]
  rw [Finset.smul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => smul_comm _ _ _)

theorem simplex_shift (v : Fin (m+1) → V m) (a : V m) (t : ℝ) :
    simplex (shifted v a t) = ((1-t) • a) +ᵥ (t • simplex v) := by
  ext x
  constructor
  · rintro ⟨c,h,rfl⟩
    exact ⟨_,⟨_,⟨c,h,rfl⟩,rfl⟩,(shifted_sum v a t h).symm⟩
  · rintro ⟨_,⟨_,⟨c,h,rfl⟩,rfl⟩,rfl⟩
    exact ⟨c,h,shifted_sum v a t h⟩

theorem shifted_area (v : Fin (m+1) → V m) (a : V m) {t : ℝ} (ht : 0 < t) :
    volume.real (simplex (shifted v a t)) = t^m * volume.real (simplex v) := by
  rw [simplex_shift,Measure.real,measure_vadd,Measure.addHaar_smul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),abs_pow,abs_of_pos ht,finrank_euclideanSpace_fin]
  rfl

def unit (i : Fin (m+1)) : Chart (m+1) := fun j => if j = i then 1 else 0

theorem unit_sum (i : Fin (m+1)) : ∑ j, unit i j = 1 := by simp [unit]

theorem unit_mem (i : Fin (m+1)) : unit i ∈ bary m :=
  ⟨fun j => by unfold unit; split <;> norm_num,unit_sum i⟩

theorem unit_decomp (u : Chart (m+1)) : ∑ i, u i • unit i = u := by
  ext j; simp [Finset.sum_apply,unit]

/-- Coordinates of a pyramid whose base is in the plane tangent at `z`. -/
structure Pyramid (m : ℕ) where
  p : V (m+1)
  z : V (m+1)
  M : Edge (m+1)
  H : ℝ
  hz : ‖z‖ = 1
  hH : 0 < H
  hp : ⟪z,p⟫ = 1-H
  he : ∀ u, ⟪z,edgeMap M u⟫ = H * ∑ i, u i

namespace Pyramid
variable (P : Pyramid m)

def e := frame P.hz

def foot := trans P.e P.hz P.p

def vertex (i : Fin (m+1)) := trans P.e P.hz (P.p + edgeMap P.M (unit i))

def face (t : ℝ) := shifted P.vertex P.foot t

def height (t : ℝ) := (1-P.H) + P.H*t

def total := actual P.p P.M

def clipped := Metric.closedBall 0 1 ∩ P.total

theorem foot_eq : embed P.e P.foot = P.p - (1-P.H) • P.z := by
  rw [foot,embed_trans _ P.hz,P.hp]

theorem vertex_eq (i) : embed P.e (P.vertex i) = P.p + edgeMap P.M (unit i) - P.z := by
  rw [vertex,embed_trans _ P.hz,inner_add_right,P.hp,P.he,unit_sum,mul_one,sub_add_cancel,one_smul]

theorem face_eq (t : ℝ) (i) :
    plane P.e (P.height t) (P.face t i) = P.p + t • edgeMap P.M (unit i) := by
  rw [plane,face,shifted,embed_add,embed_smul,embed_smul,P.foot_eq,P.vertex_eq,height]
  module

theorem face_sum (t : ℝ) {c : Chart (m+1)} (hc : c ∈ bary m) :
    plane P.e (P.height t) (∑ i, c i • P.face t i) = P.p + edgeMap P.M (t • c) := by
  have e : plane P.e (P.height t) (∑ i, c i • P.face t i) =
      ∑ i, c i • plane P.e (P.height t) (P.face t i) := by
    simp only [plane,embed_sum,embed_smul,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,hc.2,one_smul]
  rw [e]
  simp only [P.face_eq,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,hc.2,one_smul]
  let L := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+1) => ℝ)).symm.toLinearEquiv.toLinearMap).comp P.M.toLin'
  change P.p + (∑ i, c i • t • L (unit i)) = P.p + L (t • c)
  have hl := congrArg L (unit_decomp c)
  simp only [map_sum,map_smul] at hl
  rw [map_smul,← hl,Finset.smul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => smul_comm _ _ _)

theorem mem_total {t : ℝ} {x : V m} (hx : x ∈ slice P.e P.total (P.height t)) :
    t ∈ Set.Icc (0:ℝ) 1 ∧ ∃ c ∈ bary m, plane P.e (P.height t) x = P.p + edgeMap P.M (t • c) := by
  obtain ⟨u,hu,eq⟩ := hx
  have h := congrArg (fun y => ⟪P.z,y⟫) eq
  change ⟪P.z,P.p + edgeMap P.M u⟫ = ⟪P.z,plane P.e (P.height t) x⟫ at h
  rw [inner_add_right,P.hp,P.he,plane_inner _ P.hz,height,add_right_inj] at h
  have hs := mul_left_cancel₀ P.hH.ne' h
  have ht : 0 ≤ t := (sum_nonneg fun i _ => hu.1 i).trans_eq hs
  refine ⟨⟨ht,hs.symm.trans_le hu.2⟩,?_⟩
  rcases ht.eq_or_lt with ht|ht
  · rw [← ht] at hs eq ⊢
    have u0 : u = 0 := by
      ext i
      exact le_antisymm ((single_le_sum (f := u) (fun j _ => hu.1 j) (mem_univ i)).trans_eq hs) (hu.1 i)
    exact ⟨unit 0,unit_mem _,by rw [zero_smul,← u0]; exact eq.symm⟩
  · refine ⟨t⁻¹ • u,⟨fun i => mul_nonneg (inv_nonneg.mpr ht.le) (hu.1 i),?_⟩,?_⟩
    · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hs,inv_mul_cancel₀ ht.ne']
    · rw [smul_inv_smul₀ ht.ne']; exact eq.symm

theorem slice_total {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    slice P.e P.total (P.height t) = simplex (P.face t) := by
  ext x
  constructor
  · intro hx
    obtain ⟨_,c,hc,eq⟩ := P.mem_total hx
    refine ⟨c,hc,embed_injective P.e ?_⟩
    exact add_left_cancel ((P.face_sum t hc).trans eq.symm)
  · rintro ⟨c,hc,rfl⟩
    refine ⟨t • c,⟨fun i => mul_nonneg ht.1 (hc.1 i),?_⟩,(P.face_sum t hc).symm⟩
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hc.2,mul_one,ht.2]

theorem slice_outside {t : ℝ} (ht : t ∉ Set.Icc (0:ℝ) 1) :
    slice P.e P.total (P.height t) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => ht (P.mem_total h).1

def radius (t : ℝ) := √(P.H * (1-t) * (2-P.H*(1-t)))

theorem rad_pos (hH : P.H < 2) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) : 0 < P.radius t := by
  have h := mul_pos P.hH (sub_pos.mpr ht.2)
  exact sqrt_pos_of_pos (mul_pos h (sub_pos.mpr ((mul_lt_of_lt_one_right P.hH
    (sub_lt_self 1 ht.1)).trans hH)))

theorem slice_clipped (hH : P.H < 2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    slice P.e P.clipped (P.height t) = Metric.closedBall 0 (P.radius t) ∩ simplex (P.face t) := by
  have h := mul_nonneg P.hH.le (sub_nonneg.mpr ht.2)
  have hr : P.radius t ^ 2 = P.H*(1-t)*(2-P.H*(1-t)) := sq_sqrt
    (mul_nonneg h (sub_nonneg.mpr ((mul_le_of_le_one_right P.hH.le (sub_le_self 1 ht.1)).trans hH.le)))
  change slice P.e (Metric.closedBall 0 1) (P.height t) ∩ slice P.e P.total (P.height t) = _
  rw [P.slice_total ht]
  congr 1
  ext x
  simp only [slice,Set.mem_preimage,Metric.mem_closedBall,dist_zero_right]
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,plane_norm _ P.hz,height,
    ← sq_le_sq₀ (norm_nonneg _) (show 0 ≤ P.radius t from sqrt_nonneg _),hr]
  constructor <;> intro l <;> linarith only [l]

end Pyramid

#check Pyramid.slice_total
#check Pyramid.slice_clipped
#print axioms Pyramid.slice_total
#print axioms Pyramid.slice_clipped

end PachSelection.ApexSection
