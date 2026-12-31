module

public import CapIndependent
public import PachRegularRate
public import PachDiffuseRetention
public import PachUnequalSelection

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open Real Filter Topology Finset

/-- Applies both to the law (factor three) and to the samples (factor four). -/
theorem scaled_angle {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ => √(k:ℝ) * (c*regularSolidAngle k) ^ (1/(k:ℝ))) atTop
      (𝓝 (√(exp 1/(2*π)))) := by
  have h : Tendsto (fun k : ℕ => log c / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun k : ℕ => Real.exp (log c / (k:ℝ))) atTop (𝓝 (Real.exp 0)) :=
    Real.continuous_exp.continuousAt.tendsto.comp h
  have t := regularSolidAngle_limit.mul hexp
  rw [exp_zero,mul_one] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [Real.mul_rpow hc.le (regularSolidAngle_pos hk).le,Real.rpow_def_of_pos hc,
    mul_one_div,mul_assoc,mul_comm (regularSolidAngle k ^ (1/(k:ℝ)))]

/-- The two bounds are realized on the same samples for independently
    prescribed sufficiently large sizes. The lower selection has interior
    containment, whereas the obstruction even applies to closed simplices. -/
theorem matching_base :
    ∃ L : ℕ → ℝ, (∀ k, 0 ≤ L k) ∧ Tendsto (fun k => L k/((k:ℝ)+1)) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ => √(k:ℝ) * retainedFraction L k ^ (1/(k:ℝ))) atTop
        (𝓝 (√(exp 1/(2*π)))) ∧
      Tendsto (fun k : ℕ => √(k:ℝ) * (4*regularSolidAngle k) ^ (1/(k:ℝ))) atTop
        (𝓝 (√(exp 1/(2*π)))) ∧
      ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, ∀ n : Fin (k+1) → ℕ, (∀ i, N ≤ n i) →
        ∃ X : ∀ i, Fin (n i) → PachPoint k, Joint X ∧ (∀ i, Robust (X i)) ∧
          Obstructs X (4 * regularSolidAngle k) ∧
          ∃ (Y : Fin (k+1) → Finset (PachPoint k)) (p : PachPoint k),
            (∀ i, Y i ⊆ points (X i) ∧ retainedFraction L k * n i ≤ ((Y i).card:ℝ)) ∧
            ∀ y : Fin (k+1) → PachPoint k, (∀ i, y i ∈ Y i) →
              p ∈ interior (convexHull ℝ (Set.range y)) := by
  obtain ⟨L,nn,loss,rate,select⟩ := theorem2_triple_prime
  refine ⟨L,nn,loss,rate,scaled_angle (by norm_num),?_⟩
  filter_upwards [eventually_ge_atTop 63,select] with k hk sel
  obtain ⟨N,find⟩ := matching_sizes hk
  refine ⟨N+1,fun n hn => ?_⟩
  obtain ⟨X,hx,robust,bound⟩ := find n (fun i => (Nat.le_succ N).trans (hn i))
  have lower := (sel.1.all_classes (retainedFraction_pos L k)).2.1
  obtain ⟨Y,p,sub,common⟩ := lower (fun i => points (X i)) (fun i => card_pos.mp (by
    rw [hx.card]; exact lt_of_lt_of_le (Nat.succ_pos _) (hn i)))
  refine ⟨X,hx,robust,bound,Y,p,fun i => ?_,fun y hy => (common y hy).2 ?_⟩
  · exact ⟨(sub i).1,by simpa only [hx.card i] using (sub i).2⟩
  intro z hz
  choose j _hj eq using fun i => mem_image.mp (hz i)
  let e : Fin (k+1) ↪ (Σ i, Fin (n i)) := ⟨fun i => ⟨i,j i⟩,fun _ _ h => congrArg Sigma.fst h⟩
  have he : population X ∘ e = z := funext eq
  exact he ▸ hx.2 e

end PachSelection.LiftBound.Cap
