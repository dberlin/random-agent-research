module

public import ClusterSqueeze
public import PachUnitRows
import all PachClusterExact

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Cluster
open Finset Filter Topology
variable {m : ℕ} {p : ℝ}

private lemma initial_limit (m : ℕ) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => chance univ (rows m (d n) 0)) atTop (𝓝 (1/2)) := by
  have hc : Continuous (fun x : ℝ => chance univ (rows m x 0)) :=
    (sections (continuous_volume m) 0).1
  rw [← initial m]
  exact (hc.tendsto 0).comp hd

private lemma perturb_sequence (m : ℕ) (hp : 0 < p) (hp' : p < 1/2) :
    ∃ d t : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ n,
      t n < 1 ∧ LinearIndependent ℝ (rows m (d n) (t n)) ∧ chance univ (rows m (d n) (t n)) = p := by
  let a (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have rise := initial_limit m ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp (rise.eventually (lt_mem_nhds hp'))
  let d (n : ℕ) := a (n+N)
  have step (n : ℕ) : ∃ t : ℝ, t < 1 ∧ LinearIndependent ℝ (rows m (d n) t) ∧
      chance univ (rows m (d n) t) = p := by
    have upper : p < chance univ (rows m (d n) 0) := hN _ (Nat.le_add_left _ _)
    have hc : Continuous (fun t => chance univ (rows m (d n) t)) :=
      (sections (continuous_volume m) (d n)).2
    obtain ⟨t,h₀,h₁,eq⟩ := interior_value hc hp upper (opposed m (d n))
    exact ⟨t,h₁,independent m (by unfold d a; positivity) h₀ h₁,eq⟩
  choose t h using step
  exact ⟨d,t,ha.comp (tendsto_add_atTop_nat N),h⟩

/-- Genuine spherical simplices at one fixed volume. The two extreme
    angles converge to the same value; every other one converges to p. -/
theorem angle_sequence (hm : 0 < m) (hp : 0 < p) (hp' : p < 1/2) :
    ∃ U : ℕ → Simplex (m+2), (∀ n, (U n).volume = p) ∧
      Tendsto (fun n => (U n).angle 0) atTop (𝓝 (1/4+p/2)) ∧
      Tendsto (fun n => (U n).angle (Fin.succ 0)) atTop (𝓝 (1/4+p/2)) ∧
      ∀ i : Fin m, Tendsto (fun n => (U n).angle i.succ.succ) atTop (𝓝 p) := by
  obtain ⟨d,t,hd,h⟩ := perturb_sequence m hp hp'
  let u n := rows m (d n) (t n)
  have li (n) : LinearIndependent ℝ (u n) := (h n).2.1
  have vol (n) : chance univ (u n) = p := (h n).2.2
  let U (n : ℕ) : Simplex (m+2) := ⟨unitRows (u n),unitRows_independent (li n),unitRows_diag (li n)⟩
  have ang (n i) : (U n).angle i = deletion (u n) i := unitRows_chance (univ.erase i) (li n)
  have lim := initial_limit m hd
  have low : Tendsto (fun n => (chance univ (rows m (d n) 0)+p)/2) atTop (𝓝 (1/4+p/2)) := by
    rw [show 1/4+p/2 = (1/2+p)/2 by ring]
    exact (lim.add_const p).div_const 2
  have first : Tendsto (fun n => (U n).angle 0) atTop (𝓝 (1/4+p/2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun n => ?_) (fun n => ?_)
    · rw [ang,← vol n]
      exact extreme_bound m _ (h n).1
    · rw [ang,← vol n]
      exact extreme_upper hm _ _
  refine ⟨U,fun n => (unitRows_chance _ (li n)).trans (vol n),first,?_,fun i => ?_⟩
  · have swap : (fun n => (U n).angle (Fin.succ 0)) = (fun n => (U n).angle 0) := by
      funext n
      rw [ang,ang]
      exact (reflected m (d n) (t n)).symm
    rw [swap]
    exact first
  · have top : Tendsto (fun n => p+1/2-chance univ (rows m (d n) 0)) atTop (𝓝 p) := by
      simpa using lim.const_sub (p+1/2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds top (fun n => ?_) (fun n => ?_)
    · rw [ang,← vol n]; exact deletion_least _ _
    · rw [ang,← vol n,le_sub_iff_add_le]
      exact middle_bound _ _ (h n).1 i

end PachSelection.Spherical.Cluster
