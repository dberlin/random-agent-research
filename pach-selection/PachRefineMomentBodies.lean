module

public import PachRefineExtend
public import PachRefineMomentMetric
public import PachRefineSeed

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Metric WithLp Finset
open scoped Pointwise
variable {d : ℕ} {κ : Fin d → Type*} [∀ i, Fintype (κ i)]
  {Q : ∀ i, κ i → Mat d} {y : ∀ i, κ i → Vec d} {L : ∀ i, κ i → ℝ} {δ : ℝ}

lemma body_compact (y : ∀ i, κ i → Vec d) (i : Fin d) : IsCompact (body y i) :=
  ((Set.finite_range _).union (Set.finite_range _)).isCompact_convexHull ℝ

omit [∀ i, Fintype (κ i)] in
lemma body_atom (y : ∀ i, κ i → Vec d) (i : Fin d) (j : κ i) : toLp 2 (y i j) ∈ body y i :=
  subset_convexHull ℝ _ (Or.inl ⟨j,rfl⟩)

namespace Lists
variable (h : Lists Q y L δ)
include h

lemma body_zero (tiny : 10*δ^2 < 1) (i : Fin d) : 0 ∈ body y i := by
  obtain ⟨j⟩ := h.atom tiny i
  have n : -toLp 2 (y i j) ∈ body y i := subset_convexHull ℝ _ (Or.inr ⟨j,rfl⟩)
  have p := (convex_convexHull ℝ _) (body_atom y i j) n (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [smul_neg,add_neg_cancel] at p
  exact p

lemma body_unit (i) (v : Space d) (hv : v ∈ body y i) : ‖v‖ ≤ 1 := by
  have sub : body y i ⊆ closedBall 0 1 := by
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · simpa only [mem_closedBall,dist_zero_right] using h.unit i j
    simpa only [mem_closedBall,dist_zero_right,norm_neg] using h.unit i j
  simpa only [mem_closedBall,dist_zero_right] using sub hv

lemma metrics (tiny : 10*δ^2 < 1) (hd : 0 < d) (dp : 0 < δ) (du : δ ≤ 1)
    {τ : ℝ} (tp : 0 < τ) (tu : τ ≤ 1) :
    ∃ (H T M : Fin d → Mat d) (P : Fin d → Map d),
      ∀ i, BodyMetric (body y i) δ τ (H i) (T i) (M i) (P i) := by
  choose H T M P spec using fun i => body_metric (body_compact y i) ⟨0,h.body_zero tiny i⟩
    (h.body_unit i) hd dp du tp tu
  exact ⟨H,T,M,P,spec⟩

lemma chosen_upper {I : Finset (Fin d)} {Y : Fin d → Space d} (pick : chosen y I Y) :
    (gramOn Y I).det ≤ 1 := by
  have inj : Set.InjOn Fin.val (↑I : Set (Fin d)) := fun _ _ _ _ e => Fin.ext e
  rw [det_gramOn_eq_prod Y inj]
  refine le_trans (b := ∏ _i ∈ I, (1:ℝ)) ?_ (by simp)
  refine prod_le_prod₀ (fun i _ => sq_nonneg _) fun i hi => ?_
  obtain ⟨j,e⟩ := pick i hi
  have norm := (sp Y (prev Fin.val I i))ᗮ.norm_starProjection_apply_le (Y i)
  exact pow_le_one₀ (norm_nonneg _) (norm.trans (e.symm ▸ h.unit i j))

lemma seed_potential {x : ℝ} (xp : 0 ≤ x) (eq : δ = exp (-x)) (tiny : 20*δ ≤ 1)
    (hd : 0 < d) (S : Finset (Fin d)) (small : 2*S.card ≤ d) (P : Fin d → Map d)
    (large : ∀ i v, ‖v‖ ≤ ‖P i v‖) :
    ∃ I ⊆ S, ∃ Y : Fin d → Space d, chosen y I Y ∧ x*(S.card-I.card:ℕ) ≤ 3*S.card ∧
      0 < (gramOn Y I).det ∧ (d:ℝ)*(-3*S.card) ≤ potential P Y I := by
  obtain ⟨I,sub,v,sel,loss,gain⟩ := h.seed xp eq tiny hd S small
  let Y := fun i => toLp 2 (v i)
  rw [rowGram_eq_gramOn] at gain
  refine ⟨I,sub,Y,?_,loss,(exp_pos _).trans_le gain,?_⟩
  · intro i hi
    obtain ⟨j,e⟩ := sel i hi
    exact ⟨j,congrArg (toLp 2) e⟩
  have paid (i) : -3*(S.card:ℝ) ≤ log (jac (P i) Y I) := by
    have z := log_le_log (exp_pos _) (gain.trans (jac_lower (P i) (large i) Y I))
    rwa [log_exp] at z
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,potential] using
    sum_le_sum (s := univ) (fun i _ => paid i)

end Lists
end PachSelection.Refine
