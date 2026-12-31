module

public import ClusterSequence
public import PachPropositionFifteen
public import PachSphericalSupport

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open Finset Filter Topology
variable {n : ℕ} {p : ℝ}

/-- At every prescribed volume the planar envelope is a limit through
    nonsingular systems. Their least angle converges to the volume. -/
theorem cluster_limits (hn : 3 ≤ n) (hp : 0 < p) (hp' : p < 1/2) :
    ∃ U : ℕ → Simplex n, (∀ k, (U k).volume = p) ∧
      Tendsto (fun k => ∏ i, (U k).angle i) atTop (𝓝 (p^(n-2)*(1/4+p/2)^2)) ∧
      Tendsto (fun k => univ.inf' ⟨(⟨0,by omega⟩ : Fin n),mem_univ _⟩ (U k).angle) atTop (𝓝 p) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  have hm : 0 < m := by omega
  obtain ⟨U,vol,first,second,rest⟩ := Cluster.angle_sequence hm hp hp'
  refine ⟨U,vol,?_,?_⟩
  · have middle := tendsto_finsetProd (f := fun i : Fin m => fun k => (U k).angle i.succ.succ)
      (a := fun _ => p) univ (fun i _ => rest i)
    rw [prod_const,card_univ,Fintype.card_fin] at middle
    simp only [Fin.prod_univ_succ,Nat.add_sub_cancel]
    rw [mul_comm (p^m),sq,mul_assoc]
    exact first.mul (second.mul middle)
  · let j : Fin m := ⟨0,hm⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (rest j)
      (fun k => le_inf' _ _ fun i _ => ?_) (fun k => inf'_le _ (mem_univ _))
    exact (vol k).symm.trans_le (deletion_least _ _)

/-- The clustered counterexamples strictly improve the geometric mean
    and strictly worsen the minimum at the very same volume. -/
theorem cluster_tradeoff (hn : 4 ≤ n) {S : Simplex n} {r : ℝ} (hS : S.Regular r)
    (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ U : ℕ → Simplex n, (∀ k, (U k).volume = S.volume) ∧
      Tendsto (fun k => ∏ i, (U k).angle i) atTop (𝓝 (S.volume^(n-2)*(1/4+S.volume/2)^2)) ∧
      ∀ᶠ k in atTop, S.geometricMean < (U k).geometricMean ∧
        ∃ j, ∀ i, (U k).angle j < S.angle i := by
  obtain ⟨hp,hp',gap⟩ := regular_product_gap hn hS hr hr'
  obtain ⟨U,vol,limit,low⟩ := cluster_limits (by omega : 3 ≤ n) hp hp'
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  have hmin : S.volume < univ.inf' ne S.angle :=
    (lt_inf'_iff ne).mpr fun i _ => strict_deletion S.independent i
  refine ⟨U,vol,limit,?_⟩
  filter_upwards [limit.eventually (lt_mem_nhds gap),low.eventually (gt_mem_nhds hmin)] with k big small
  have hn' : 0 < n := by omega
  refine ⟨Real.rpow_lt_rpow (prod_nonneg fun _ _ => chance_nonneg _ _) big (by positivity),?_⟩
  obtain ⟨j,_,eq⟩ := exists_mem_eq_inf' ne (U k).angle
  have drop : univ.inf' ne (U k).angle < univ.inf' ne S.angle := small
  exact ⟨j,fun i => eq.symm.trans_lt (drop.trans_le (inf'_le _ (mem_univ i)))⟩

end PachSelection.Spherical
