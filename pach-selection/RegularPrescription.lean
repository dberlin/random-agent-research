module

public import RegularPath
public import RegularOrdering
public import ClusterTradeoff

@[expose] public section
namespace PachSelection.Spherical
open Filter Topology RegularPath Finset
variable {n : ℕ} {p : ℝ}

/-- Every volume in the open interval is realized by a regular frame.
    The correlation is strictly between the two singular endpoints. -/
theorem prescribed_regular (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1/2) :
    ∃ r ∈ Set.Ioo (left n) 1, ∃ R : Simplex n, R.Regular r ∧ R.volume = p := by
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc ((left_neg hn).le.trans zero_le_one)
    (continuous_mass hn) (show p ∈ Set.Icc (mass n (left n)) (mass n 1) by
      rw [left_mass hn,right_mass hn]
      exact ⟨hp.le,hp'.le⟩)
  have interior : r ∈ Set.Ioo (left n) 1 := by
    refine ⟨hr.1.lt_of_ne ?_,hr.2.lt_of_ne ?_⟩
    · intro he
      subst r
      exact hp.ne ((left_mass hn).symm.trans e)
    · intro he
      subst r
      exact hp'.ne (e.symm.trans (right_mass hn))
  have diag (i : Fin n) : gram (rows n r) i i = 1 := by simpa using covariance hn hr i i
  exact ⟨r,interior,⟨rows n r,independent hn interior,diag⟩,covariance hn hr,e⟩

theorem unique_correlation (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1/2) :
    ∃! r, ∃ R : Simplex n, R.Regular r ∧ R.volume = p := by
  obtain ⟨r,_,R,reg,vol⟩ := prescribed_regular hn hp hp'
  refine ⟨r,⟨R,reg,vol⟩,?_⟩
  rintro s ⟨S,hS,e⟩
  exact le_antisymm (le_of_not_gt fun h => (regular_volume_strict hn reg hS h).ne (vol.trans e.symm))
    (le_of_not_gt fun h => (regular_volume_strict hn hS reg h).ne (e.trans vol.symm))

/-- Proposition 15 in terms of the prescribed volume alone. Both the
    regular system and its competing nondegenerate simplices are constructed. -/
theorem prescribed_counterexamples (hn : 4 ≤ n) (hlo : 1/(2:ℝ)^n ≤ p) (hp' : p < 1/2) :
    ∃ (r : ℝ) (R : Simplex n) (S : ℕ → Simplex n) (i : Fin n),
      0 ≤ r ∧ r < 1 ∧ R.Regular r ∧ R.volume = p ∧ (∀ l, (S l).volume = p) ∧
      Tendsto (fun l => ∏ j, (S l).angle j) atTop (𝓝 (p^(n-2)*(1/4+p/2)^2)) ∧
      Tendsto (fun l => (S l).angle i) atTop (𝓝 p) ∧
      ∀ᶠ l in atTop, R.geometricMean < (S l).geometricMean ∧ ∀ j, (S l).angle i < R.angle j := by
  have hn' : 2 ≤ n := by omega
  obtain ⟨r,hr,R,hR,vol⟩ := prescribed_regular hn' (lt_of_lt_of_le (by positivity) hlo) hp'
  have lo := (regular_volume_threshold hn' hR).mp (hlo.trans_eq vol.symm)
  obtain ⟨U,hU,limit,low⟩ := cluster_limits (by omega : 3 ≤ n) (lt_of_lt_of_le (by positivity) hlo) hp'
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  choose j _mem hj using fun k => exists_mem_eq_inf' ne (U k).angle
  obtain ⟨i,hi⟩ := Finite.exists_infinite_fiber j
  have many : {k | j k = i}.Infinite := Set.infinite_coe_iff.mp hi
  have often (N : ℕ) : ∃ k > N, j k = i := by
    obtain ⟨k,hk,lt⟩ := many.exists_gt N
    exact ⟨k,lt,hk⟩
  obtain ⟨φ,hφ,hjφ⟩ := Nat.exists_strictMono_subsequence often
  let S := U ∘ φ
  have last : Tendsto (fun k => (S k).angle i) atTop (𝓝 p) := by
    refine (low.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun k => ?_)
    exact (hj (φ k)).trans (congrArg (U (φ k)).angle (hjφ k))
  have total : Tendsto (fun k => ∏ a, (S k).angle a) atTop (𝓝 (p^(n-2)*(1/4+p/2)^2)) :=
    limit.comp hφ.tendsto_atTop
  have gap := (regular_product_gap hn hR lo hr.2).2.2
  rw [vol] at gap
  have above : p < univ.inf' ne R.angle := (lt_inf'_iff ne).mpr fun a _ =>
    vol.symm.trans_lt (strict_deletion R.independent a)
  refine ⟨r,R,S,i,lo,hr.2,hR,vol,fun k => hU (φ k),total,last,?_⟩
  filter_upwards [total.eventually (Ioi_mem_nhds gap),last.eventually (Iio_mem_nhds above)]
    with k big small
  have pos : 0 < n := by omega
  refine ⟨Real.rpow_lt_rpow (prod_nonneg fun _ _ => chance_nonneg _ _) big (by positivity),?_⟩
  intro a
  exact lt_of_lt_of_le small (inf'_le _ (mem_univ a))

end PachSelection.Spherical
