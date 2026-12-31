module

public import PachTetraFeasible

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Real Finset Orthant Topology Filter
variable {t : ℝ} {u : Frame}

def score (A d : Table) := ∑ i, ∑ j, d i j * theta A i j

lemma slope_velocity (h : Essential u) (d : Table) :
    slope (velocity (gram u) d) (gram u) = -(2/π)*score (gram u) d := by
  unfold slope score
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases he : i = j
  · subst j; simp [term,theta_diag]
  have hd := sqrt_pos.mpr (pair_positive h he)
  rw [term,ite_eq_right he,velocity]
  field_simp

/-- Necessary first-order inequality. Strictly decreasing every active
perimeter ensures feasibility for a short segment. At a singular starting
point the variation must also be strictly positive on the kernel. -/
theorem stationary_strict (hP : Plackett Index) (hm : Minimizes t u) (h : Essential u)
    {d : Table} (hs : ∀ i j, d i j = d j i)
    (hd : ∀ i, perimeter u i = 3*t → perimeterSum d i < 0)
    (hk : ∀ a : Index → ℝ, a ≠ 0 → (∑ i, a i • u i) = 0 → 0 < quad (velocity (gram u) d) a) :
    score (gram u) d ≤ 0 := by
  by_contra! hpos
  let B := velocity (gram u) d
  have hn : slope B (gram u) < 0 := by
    rw [show B = velocity (gram u) d from rfl,slope_velocity h]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (by norm_num) pi_pos)) hpos
  have hn' : ∀ᶠ s in 𝓝[>] (0:ℝ), slope B (line (gram u) B s) < 0 := by
    have hc : Continuous (line (gram u) B) := by unfold line; fun_prop
    have hl : Tendsto (line (gram u) B) (𝓝[>] 0) (𝓝 (gram u)) := by
      have he : line (gram u) B 0 = gram u := by funext i j; simp [line]
      simpa only [he] using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto)
    exact ((slope_continuous h B).tendsto.comp hl).eventually (Iio_mem_nhds hn)
  have hnear := ((positive_line (velocity_symm u hs) hk).and hn').and (feasible_line hm.1 h d hd)
  obtain ⟨s,hs',hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hnear
  obtain ⟨⟨hp,_⟩,hf⟩ := hb (Set.right_mem_Ioc.mpr hs')
  have ht := line_descent hP hm.1.1 hs' (velocity_diag hm.1.1 d) (fun a ha => (hb ha).1)
  obtain ⟨v,hv⟩ := realize_positive hp
  have hv' : v ∈ admissible t := by
    refine ⟨fun i => ?_,fun i => ?_⟩
    · rw [hv,line,velocity_diag hm.1.1,hm.1.1,mul_zero,add_zero]
    · change perimeterSum (angleTable (gram v)) i ≤ _
      rw [hv]; exact hf i
  exact ht.not_ge ((hm.2 v hv').trans_eq (chance_eq univ hp hv))

/-- In the positive-definite region no condition on the kernel remains.
Subtract a small constant from every edge speed to turn weak inequalities
into strict ones, then pass to the limit. -/
theorem stationary (hP : Plackett Index) (hm : Minimizes t u) (hu : LinearIndependent ℝ u)
    {d : Table} (hs : ∀ i j, d i j = d j i)
    (hd : ∀ i, perimeter u i = 3*t → perimeterSum d i ≤ 0) : score (gram u) d ≤ 0 := by
  let w (s : ℝ) : Table := fun i j => d i j-s
  have hc : Continuous (fun s => score (gram u) (w s)) := by unfold score w; fun_prop
  have he : w 0 = d := by funext i j; simp [w]
  have hl : Tendsto (fun s => score (gram u) (w s)) (𝓝[>] 0) (𝓝 (score (gram u) d)) := by
    simpa only [he] using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto)
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with s hs'
  refine stationary_strict hP hm ⟨independent_positive hu,strict_deletion hu⟩
    (fun i j => by simp only [w,hs i j]) ?_ ?_
  · intro i hi
    have hle := hd i hi
    unfold perimeterSum w
    unfold perimeterSum at hle
    linarith only [hle,show 0 < s from hs']
  · intro a ha hz
    exact (ha (funext (Fintype.linearIndependent_iff.mp hu a hz))).elim

end PachSelection.Spherical.Tetra
