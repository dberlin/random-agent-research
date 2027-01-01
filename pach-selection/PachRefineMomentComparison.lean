module

public import PachRefineMomentParameters
public import PachRefineMomentRecovery

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Filter Topology

lemma comparison_scale {d : ℕ} (hd : 0 < d) :
    4*(d:ℝ)^(-2/5:ℝ) = exp (-((2/5)*log d-log 4)) := by
  have dp : (0:ℝ) < d := by positivity
  rw [rpow_def_of_pos dp,neg_sub,sub_eq_add_neg,exp_add,exp_log (by norm_num : (0:ℝ) < 4)]
  congr 2
  ring

theorem comparison_eventually (e : ℝ) (he : 0 < e) (hu : e < 1/100) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      let r := (d:ℝ)^(-2/5:ℝ)
      let δ := 4*r
      let a := 1/6-e
      let f := 1/4-e/2
      let l := a/2+e/4
      let lam := δ^a
      ∀ (κ : Fin d → Type*) [∀ i, Fintype (κ i)] (Q : ∀ i, κ i → Mat d)
        (y : ∀ i, κ i → Vec d) (L : ∀ i, κ i → ℝ),
        Lists Q y L δ → Comparison Q y δ f l lam c C := by
  refine ⟨(e/64)^2/2,7,by positivity,by norm_num,?_⟩
  let x := fun d : ℕ => (2/5:ℝ)*log d-log 4
  have cast : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have big : Tendsto x atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(Real.tendsto_log_atTop.comp cast).eventually (eventually_ge_atTop
      ((5/2)*(b+log 4)))] with d h
    change _ ≤ log d at h
    unfold x
    linarith only [h]
  filter_upwards [eventually_ge_atTop 2,big.eventually (eventually_ge_atTop 688),
    big.eventually (eventually_ge_atTop (10000/e)),big.eventually (eventually_ge_atTop (16384/e^2)),
    cast.eventually (eventually_ge_atTop (16/e))] with d hd hx h1 h2 size
  have upper : x d ≤ log d := by
    have p := log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    unfold x at hx ⊢
    linarith only [hx,p]
  have policy := policy_parameters he hu hd hx
    (by linarith only [(div_le_iff₀ he).mp h1])
    (by linarith only [(div_le_iff₀ (sq_pos_of_pos he)).mp h2]) size upper
  dsimp only
  intro κ inst Q y L h
  have eq : 4*(d:ℝ)^(-2/5:ℝ) = exp (-(x d)) := comparison_scale (by omega)
  rw [eq] at h ⊢
  rw [← Real.exp_mul,show -(x d)*(1/6-e) = -(1/6-e)*x d by ring]
  exact Policy.comparison policy h

end PachSelection.Refine
