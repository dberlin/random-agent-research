module

public import FaceFGActive
public import FaceFGNeedles
public import FaceFGRescale

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set Real MeasureTheory

variable {d : ℝ → ℝ}

def mass (d : ℝ → ℝ) := ∫ t, d t ∂baseLaw

def weighted (d : ℝ → ℝ) (x y : Plane) (g : Test) := ∫ t, d t*g (path x y t) ∂baseLaw

def normalizedLaw (d : ℝ → ℝ) (x y : Plane) : Law := fun g => weighted d x y g/mass d

lemma base_integral {f : ℝ → ℝ} (hf : ∀ t, t ∉ Icc (0:ℝ) 1 → f t = 0) :
    (∫ t, f t ∂baseLaw) = ∫ t, f t := by
  rw [← full_interval zero_le_one hf,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

lemma Active.integrable (h : Active d) : Integrable d volume := by
  have he : (Icc (0:ℝ) 1).indicator d = d := by
    funext t
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · exact indicator_of_mem ht _
    rw [indicator_of_notMem ht,h.inside t ht]
  have hi : IntegrableOn d (Icc (0:ℝ) 1) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc,integrableOn_Ioc_iff_integrableOn_Ioo]
    exact h.int
  exact he ▸ hi.integrable_indicator measurableSet_Icc

lemma path_inside {K : Set Plane} (hv : Convex ℝ K) {x y : Plane} (hx : x ∈ K) (hy : y ∈ K)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : path x y t ∈ K := hv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

lemma path_comp (x y : Plane) (a b t : ℝ) :
    path (path x y a) (path x y b) t = path x y (a+(b-a)*t) := by unfold path; module

lemma Active.member (h : Active d) {K : Set Plane} (hv : Convex ℝ K) {x y : Plane}
    (hx : x ∈ K) (hy : y ∈ K) : normalizedLaw d x y ∈ needles K := by
  obtain ⟨a,b,ha,hb,hab,hc,hz⟩ := h.support
  have hm : Marginal d a b := ⟨hab,h.nonneg,h.integrable,h.mass.trans_eq (base_integral h.inside),hz,hc⟩
  refine ⟨_,path_inside hv hx hy ⟨ha,hab.le.trans hb⟩,_,path_inside hv hx hy ⟨ha.trans hab.le,hb⟩,
    _,hm.unit_profile,?_⟩
  funext g
  unfold normalizedLaw weighted NeedleSelection.mass segmentLaw integralProfile
  rw [base_integral h.inside,base_integral (f := fun t => d t*g (path x y t))
    (fun t ht => by rw [h.inside t ht,zero_mul])]
  simp_rw [path_comp]
  exact (rescaled_integral (fun t => g (path x y t)) hab.le hz).symm

end PachSelection.Orthant.NeedleSelection
