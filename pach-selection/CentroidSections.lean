module

public import CentroidJensen
public import PachBrunn
public import Mathlib.Probability.ConditionalProbability

@[expose] public section
noncomputable section
namespace PachSelection.Centroid
open MeasureTheory ProbabilityTheory Module Set
open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : Set E} {μ : Measure E}

def cut (K : Set E) (f : E →L[ℝ] ℝ) (t : ℝ) := closure K ∩ {x | t ≤ f x}

lemma cut_volume (op : IsOpen K) (cv : Convex ℝ K) (p : 0 < volume.real K)
    (f : E →L[ℝ] ℝ) (t : ℝ) :
    volume.real (cut K f t) = volume.real K * tail (ProbabilityTheory.cond volume K) f t := by
  have same : cut K f t =ᵐ[volume] K ∩ {x | t ≤ f x} :=
    (closure_ae_eq_of_null_frontier (cv.addHaar_frontier volume)).inter Filter.EventuallyEqSet.rfl
  simp only [tail,measureReal_def,measure_congr same,cond_apply op.measurableSet,
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  rw [← mul_assoc,mul_inv_cancel₀ (show (volume K).toReal ≠ 0 from p.ne'),one_mul]

private lemma radius {A : Set E} (hd : finrank ℝ E = 4) (p : 0 < volume.real K)
    (q : 0 < volume.real A) {r : ℝ} (hr : 0 ≤ r)
    (h : volume.real A = volume.real K * r^4) : sectionRadius A = sectionRadius K * r := by
  have d : 0 < finrank ℝ E := by omega
  have hK := sectionRadius_volume d p
  have hA := sectionRadius_volume d q
  rw [hd] at hK hA
  have e : sectionRadius A ^ 4 = (sectionRadius K * r) ^ 4 := by
    apply mul_left_cancel₀ (ballKappa_pos (by decide : 0 < 4)).ne'
    rw [hA,mul_pow,← mul_assoc,hK,h]
  have a := sectionRadius_pos A
  have b := mul_nonneg (sectionRadius_pos K).le hr
  exact le_antisymm (le_of_not_gt fun lt => e.symm.not_lt (pow_lt_pow_left₀ lt b (by decide)))
    (le_of_not_gt fun lt => e.not_lt (pow_lt_pow_left₀ lt a.le (by decide)))

lemma normalized {f : E →L[ℝ] ℝ} (hd : finrank ℝ E = 4) (p : 0 < volume.real K)
    (equal : ∀ t, volume.real (cut K f t) = volume.real K * tail μ f t)
    {t : ℝ} (ht : 0 < tail μ f t) :
    sectionRadius (cut K f t) = sectionRadius K * root μ f t := by
  refine radius hd p ((mul_pos p ht).trans_eq (equal t).symm) (root_nonneg ..) ?_
  rw [fourth,equal]

lemma cut_concave {f : E →L[ℝ] ℝ} (hd : finrank ℝ E = 4) (p : 0 < volume.real K)
    (bounded : Bornology.IsBounded K) (cv : Convex ℝ K)
    (equal : ∀ t, volume.real (cut K f t) = volume.real K * tail μ f t) :
    ConcaveOn ℝ {t | 0 < tail μ f t} (root μ f) := by
  have compact (t) : IsCompact (cut K f t) :=
    bounded.isCompact_closure.inter_right (isClosed_le continuous_const f.continuous)
  have convex (t) : Convex ℝ (cut K f t) := cv.closure.inter (convex_halfSpace_ge f.isLinear t)
  have estimate {x y a b : ℝ} (hx : 0 < tail μ f x) (hy : 0 < tail μ f y)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b = 1) :
      0 < tail μ f (a*x+b*y) ∧ a * root μ f x + b * root μ f y ≤ root μ f (a*x+b*y) := by
    obtain ⟨pos,le⟩ := sectionRadius_concave (by omega : 0 < finrank ℝ E) (compact x) (compact y)
      (convex x) (convex y) ((mul_pos p hx).trans_eq (equal x).symm)
      ((mul_pos p hy).trans_eq (equal y).symm) (compact (a*x+b*y)) ha hb sum (by
        intro u hu v hv
        refine ⟨cv.closure hu.1 hv.1 ha hb sum,?_⟩
        change a*x+b*y ≤ f (a • u+b • v)
        rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb))
    rw [equal] at pos
    have ht := pos_of_mul_pos_right pos p.le
    rw [normalized hd p equal hx,normalized hd p equal hy,normalized hd p equal ht] at le
    refine ⟨ht,(mul_le_mul_iff_right₀ (sectionRadius_pos K)).mp ?_⟩
    rw [mul_add,mul_left_comm _ a,mul_left_comm (sectionRadius K) b]
    exact le
  constructor
  · intro x hx y hy a b ha hb sum
    exact (estimate hx hy ha hb sum).1
  · intro x hx y hy a b ha hb sum
    exact (estimate hx hy ha hb sum).2

end PachSelection.Centroid
