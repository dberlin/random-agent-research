module

public import PachLocalIncidence
public import PachFacetSmall

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Filter Topology Real Finset
variable {ι : Type} [Fintype ι]

def frobenius (A : ArrayOn ι) := √(∑ i, ∑ j, (A i j)^2)

lemma frobenius_continuous : Continuous (frobenius (ι := ι)) := by unfold frobenius; fun_prop

lemma frobenius_sq (A : ArrayOn ι) : frobenius A ^ 2 = ∑ i, ∑ j, (A i j)^2 :=
  sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

lemma entry_frobenius (A : ArrayOn ι) (i j : ι) : |A i j| ≤ frobenius A := by
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  exact (single_le_sum (f := fun j => (A i j)^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
    (single_le_sum (f := fun i => ∑ j, (A i j)^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))

omit [Fintype ι] in
lemma entry_tendsto {B : ℕ → ArrayOn ι} {A : ArrayOn ι} (h : Tendsto B atTop (𝓝 A)) (i j : ι) :
    Tendsto (fun k => B k i j) atTop (𝓝 (A i j)) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j

end PachSelection.Orthant

namespace PachSelection.FacetWeights
open Orthant Filter Topology Real Finset
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

def distance := frobenius F.H

def direction : ArrayOn ι := fun i j => F.H i j / F.distance

lemma distance_nonneg : 0 ≤ F.distance := sqrt_nonneg _

lemma distance_pos (hn : ∃ i j, i ≠ j ∧ F.x i j ≠ s n) : 0 < F.distance := by
  obtain ⟨i,j,hij,h⟩ := hn
  have he : F.H i j ≠ 0 := by rw [H,ite_eq_right hij]; exact sub_ne_zero.mpr h
  exact (abs_pos.mpr he).trans_le (entry_frobenius F.H i j)

lemma direction_unit (hd : 0 < F.distance) : frobenius F.direction = 1 := by
  have hs := frobenius_sq F.direction
  simp only [direction,div_pow,← sum_div] at hs
  rw [← frobenius_sq] at hs
  change frobenius F.direction ^ 2 = F.distance ^ 2 / F.distance ^ 2 at hs
  rw [div_self (pow_ne_zero 2 hd.ne')] at hs
  nlinarith [show 0 ≤ frobenius F.direction from sqrt_nonneg _]

lemma direction_bound (hd : 0 < F.distance) : ‖F.direction‖ ≤ 1 := by
  simp only [pi_norm_le_iff_of_nonneg zero_le_one,Real.norm_eq_abs]
  exact fun i j => (entry_frobenius F.direction i j).trans_eq (F.direction_unit hd)

lemma centered_bound (i : ι) : |F.y i| ≤ F.distance := by
  rw [← F.row_full i]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, F.w j * F.distance := by
      apply sum_le_sum
      intro j _
      rw [abs_mul,abs_of_pos (F.pos j)]
      exact mul_le_mul_of_nonneg_left (entry_frobenius F.H i j) (F.pos j).le
    _ = _ := by rw [← sum_mul,F.mass,one_mul]

lemma weight_limit {G : ℕ → FacetWeights n} (h : Tendsto (fun k => (G k).distance) atTop (𝓝 0))
    (i : ι) : Tendsto (fun k => (G k).w i) atTop (𝓝 (1/((n:ℝ)+2))) := by
  have ht : Tendsto (fun k => (G k).y i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [neg_zero] using h.neg) h
    · exact fun k => (abs_le.mp ((G k).centered_bound i)).1
    · exact fun k => (abs_le.mp ((G k).centered_bound i)).2
  have hu := (ht.div_const (1+s n)).add_const (1/((n:ℝ)+2))
  rw [zero_div,zero_add] at hu
  apply hu.congr'
  filter_upwards with k
  rw [y,mul_div_cancel_left₀ _ (by unfold s; positivity),sub_add_cancel]

lemma direction_total : ∑ i, ∑ j, F.w j * F.direction i j = 0 := by
  simp only [direction,← mul_div_assoc,← sum_div,F.row_full,F.centered,zero_div]

/-- For an infinitesimal sequence the unit discrepancy converges along a
subsequence. Its total is zero by exact facet equilibrium, avoiding a
determinant Taylor remainder. -/
theorem limiting_direction (G : ℕ → FacetWeights n) (hp : ∀ k, 0 < (G k).distance)
    (ht : Tendsto (fun k => (G k).distance) atTop (𝓝 0)) :
    ∃ (A : ArrayOn ι) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => (G (φ k)).direction) atTop (𝓝 A) ∧
      (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 0) ∧ incidence A univ = 0 ∧ ∃ i j, A i j ≠ 0 := by
  obtain ⟨A,_,φ,hφ,hlim⟩ := (isCompact_closedBall (0 : ArrayOn ι) 1).tendsto_subseq
    (x := fun k => (G k).direction) (by
      intro k
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (G k).direction_bound (hp k))
  change Tendsto (fun k => (G (φ k)).direction) atTop (𝓝 A) at hlim
  have h₁ : frobenius A = 1 := by
    have he := (frobenius_continuous.tendsto A).comp hlim
    exact tendsto_nhds_unique he (tendsto_const_nhds.congr' (Eventually.of_forall fun k =>
      ((G (φ k)).direction_unit (hp _)).symm))
  refine ⟨A,φ,hφ,hlim,?_,?_,?_,?_⟩
  · intro i j
    exact tendsto_nhds_unique (entry_tendsto hlim i j) ((entry_tendsto hlim j i).congr'
      (Eventually.of_forall fun k => by simp only [direction,(G (φ k)).H_symm j i]))
  · intro i
    exact tendsto_nhds_unique (entry_tendsto hlim i i) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun k => by simp [direction,H]))
  · have h₂ : Tendsto (fun k => ∑ i, ∑ j, (G (φ k)).w j * (G (φ k)).direction i j) atTop
        (𝓝 (∑ i, ∑ j, (1/((n:ℝ)+2))*A i j)) := by
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((weight_limit ht j).comp hφ.tendsto_atTop).mul (entry_tendsto hlim i j)
    simp only [direction_total,← mul_sum] at h₂
    have he := tendsto_nhds_unique h₂ tendsto_const_nhds
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  · by_contra! h
    simp [Orthant.frobenius,h] at h₁

end PachSelection.FacetWeights
