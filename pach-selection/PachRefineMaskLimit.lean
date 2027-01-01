module

public import PachRefineMask

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Filter Topology
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

structure LocalMask (ν : Ω → ℝ) (X : Ω → ι → ℝ) (C : ℝ) where
  w : Ω → ℝ
  box : ∀ j, w j ∈ Set.Icc (0:ℝ) 1
  deficit : C*(∑ j, ν j*(1-w j)) ≤ Fintype.card ι
  charge : ∀ j v, w j*(v ⬝ᵥ X j)^2 ≤ C*localEnergy ν X w v

theorem local_mask (X : Ω → ι → ℝ) {ν : Ω → ℝ} (nn : ∀ j, 0 ≤ ν j) {C : ℝ} (hc : 0 < C) :
    Nonempty (LocalMask ν X C) := by
  let t (n : ℕ) := 1/((n:ℝ)+1)
  have tp (n) : t n ∈ Set.Ioc (0:ℝ) 1 := by
    unfold t
    exact ⟨by positivity,div_le_self zero_le_one (by simp)⟩
  have tend : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose w hw loss using fun n => regular_mask X nn hc (tp n)
  let K := {u : Ω → ℝ | ∀ j, u j ∈ Set.Icc (0:ℝ) 1}
  have compact : IsCompact K := isCompact_pi_infinite fun _ => isCompact_Icc
  have inside (n) : w n ∈ K := fun j => ⟨(tp n).1.le.trans ((hw n).1 j).1,((hw n).1 j).2⟩
  obtain ⟨u,hu,φ,inc,lim⟩ := compact.tendsto_subseq inside
  refine ⟨⟨u,hu,?_,?_⟩⟩
  · have cont : Continuous (fun x : Ω → ℝ => C*(∑ j, ν j*(1-x j))) := by fun_prop
    exact le_of_tendsto ((cont.tendsto u).comp lim) (Eventually.of_forall fun n => loss (φ n))
  intro j v
  have left := ((tendsto_pi_nhds.mp lim j).mul_const ((v ⬝ᵥ X j)^2))
  have right := (((energy_continuous ν X v).tendsto u).comp lim).const_mul C
  have extra := (tend.comp inc.tendsto_atTop).mul_const ((v ⬝ᵥ X j)^2)
  have h := le_of_tendsto_of_tendsto left (right.add extra)
    (Eventually.of_forall fun n => (hw (φ n)).2 j v)
  simpa only [zero_mul,add_zero] using h

lemma LocalMask.linear {ν : Ω → ℝ} {X : Ω → ι → ℝ} {C : ℝ} (m : LocalMask ν X C)
    (j : Ω) (v : ι → ℝ) :
    m.w j * |v ⬝ᵥ X j| ≤ Real.sqrt (C*localEnergy ν X m.w v) := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,sq_abs]
  have w : m.w j ^ 2 ≤ m.w j := by
    rw [sq]
    exact mul_le_of_le_one_right (m.box j).1 (m.box j).2
  exact (mul_le_mul_of_nonneg_right w (sq_nonneg _)).trans (m.charge j v)

end PachSelection.Refine
