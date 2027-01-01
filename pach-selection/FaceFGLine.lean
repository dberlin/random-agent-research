module

public import FaceFGLimit

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set Real Metric

variable {K : Set Plane} {p : Law} {f : Test}

/-- The absolute distance from some line has expectation zero. This also
covers vanishing proportions in the limit of the rotating bisections. -/
theorem extreme_line (hk : IsCompact K) (hp : p ∈ (feasible (family K) f).extremePoints ℝ) :
    ∃ z ∈ K, ∃ n ∈ sphere (0 : Plane) 1, p (deviation z n) = 0 := by
  obtain ⟨q,hq,r,hr,z,hz,n,hn,a,ha,hm,hf,h₀,hd⟩ := balanced_limit hk f hp.1.1
  refine ⟨z,hz,n,hn,?_⟩
  have hs := (hm (project z n)).trans h₀
  rw [hd]
  rcases ha.1.eq_or_lt with he|ha'
  · rw [← he,zero_mul] at hs ⊢; linarith only [hs]
  rcases ha.2.eq_or_lt with he|hb'
  · rw [he,sub_self,zero_mul] at hs ⊢; linarith only [hs]
  have hb := sub_pos.mpr hb'
  have hv : 0 ≤ p f := hp.1.2
  have ht : 0 ≤ a*q f := by linarith only [hv,hf,hm f]
  have hu : 0 ≤ q f := nonneg_of_mul_nonneg_right ht ha'
  have hw : 0 ≤ r f := nonneg_of_mul_nonneg_right (ht.trans_eq hf) hb
  have he := split_impossible hp hq hr hu hw ha' hb (by ring) hm (project z n)
  rw [he] at hs ⊢
  have hh : r (project z n) = 0 := by linarith only [hs]
  rw [hh,mul_zero,mul_zero,sub_zero]

end PachSelection.Orthant.NeedleSelection
