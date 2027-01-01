module

public import PachRefineSampleLists

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix WithLp Metric MeasureTheory Module Real
open scoped Pointwise
attribute [local instance] Stable.fin Stable.ne
variable {d : ℕ} {Ω : Fin d → Type} [∀ i, Fintype (Ω i)]
  {X : ∀ i, Ω i → Vec d} {p : ∀ i, Ω i → ℝ} {r : ℝ}
  (P : ∀ i, Pack (X i) (p i) r)
local notation "E" => EuclideanSpace ℝ (Fin d)

lemma packBody_compact (i : Fin d) : IsCompact (body (fun i => (P i).y) i) :=
  ((Set.finite_range _).union (Set.finite_range _)).isCompact_convexHull ℝ

lemma packBody_zero (i : Fin d) : 0 ∈ body (fun i => (P i).y) i := by
  let l : (P i).I := Classical.choice (P i).ne
  let x : E := toLp 2 ((P i).y l)
  have h : x ∈ body (fun i => (P i).y) i := subset_convexHull ℝ _ (Or.inl ⟨l,rfl⟩)
  have g : -x ∈ body (fun i => (P i).y) i := subset_convexHull ℝ _ (Or.inr ⟨l,rfl⟩)
  have cv : Convex ℝ (body (fun i => (P i).y) i) := convex_convexHull ℝ _
  have both := cv h g (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [smul_neg,add_neg_cancel] at both
  exact both

lemma packBody_bound (hu : ∀ i j, ‖toLp 2 (X i j)‖ = 1) (i : Fin d) :
    body (fun i => (P i).y) i ⊆ closedBall 0 1 := by
  have unit (l : (P i).I) : ‖toLp 2 ((P i).y l)‖ ≤ 1 := by
    rw [Pack.y,bary_lift]
    refine (norm_sum_le _ _).trans ?_
    simpa only [norm_smul,Real.norm_of_nonneg ((P i).q_nn l _),hu,mul_one] using (P i).q_sub l
  refine convexHull_min ?_ (convex_closedBall _ _)
  rintro _ (⟨l,rfl⟩|⟨l,rfl⟩)
  · exact mem_closedBall_zero_iff.mpr (unit l)
  rw [mem_closedBall_zero_iff,norm_neg]; exact unit l

lemma floor_volume (hd : 0 < d) (i : Fin d) (f : ℝ) :
    volume.real (body (fun i => (P i).y) i + closedBall 0 (4*r)) ≤ ballKappa d*(floorRadius (fun i => (P i).y) (4*r) f i)^d := by
  have kp := ballKappa_pos hd
  have nn : 0 ≤ radius (fun i => (P i).y) (4*r) i := Real.rpow_nonneg (div_nonneg measureReal_nonneg kp.le) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn
    (le_max_left _ ((4*r)^f)) d) kp.le)
  rw [radius,one_div,rpow_inv_natCast_pow (div_nonneg measureReal_nonneg kp.le) hd.ne',
    mul_div_cancel₀ _ kp.ne']

lemma active_hull (hd : 2 ≤ (d:ℝ)) (hr : 2 ≤ r*d) (small : r ≤ 1)
    (hu : ∀ i j, ‖toLp 2 (X i j)‖ = 1) (i : Fin d) {S : Finset (Ω i)}
    (active : ∀ j ∈ S, ∃ l, 0 < (P i).ν l j) :
    capHull (X i) S ⊆ body (fun i => (P i).y) i + closedBall 0 (3*r) := by
  have dp : 0 < (d:ℝ) := by linarith
  have rp : 0 < r := pos_of_mul_pos_left (by linarith : 0 < r*d) dp.le
  have close (j) (hj : j ∈ S) : ∃ l, ‖toLp 2 (X i j)-toLp 2 ((P i).y l)‖ ≤ 3*r := by
    obtain ⟨l,hl⟩ := active j hj
    have h := Pack.loss_small hd hr
    exact ⟨l,bary_near ((P i).q_nn l) ((P i).q_sub l)
      (((P i).q_loss (Nat.cast_pos.mp dp) l).trans ((h.1.trans h.2).trans
        (by nlinarith only [small,rp]))) rp.le (hu i j) ((P i).near l j hl)⟩
  refine convexHull_min ?_ ((convex_convexHull ℝ _).add (convex_closedBall _ _))
  rintro x (e|⟨j,hj,rfl⟩|neg)
  · subst x
    exact ⟨0,packBody_zero P i,0,mem_closedBall_self (by positivity),zero_add _⟩
  · obtain ⟨l,h⟩ := close j hj
    exact ⟨_,subset_convexHull ℝ _ (Or.inl ⟨l,rfl⟩),_,mem_closedBall_zero_iff.mpr h,add_sub_cancel _ _⟩
  obtain ⟨j,hj,eq⟩ := Set.mem_neg.mp neg
  obtain ⟨l,h⟩ := close j hj
  refine ⟨_,subset_convexHull ℝ _ (Or.inr ⟨l,rfl⟩),-(toLp 2 (X i j)-toLp 2 ((P i).y l)),?_,?_⟩
  · rw [mem_closedBall_zero_iff,norm_neg]; exact h
  change toLp 2 (X i j) = -x at eq
  change -(toLp 2 ((P i).y l) : E) + -(toLp 2 (X i j)-toLp 2 ((P i).y l)) = x
  rw [← neg_add,add_sub_cancel,eq,neg_neg]

lemma stable_volume (hd : 2 ≤ (d:ℝ)) (hr : 2 ≤ r*d) (small : r ≤ 1)
    (hu : ∀ i j, ‖toLp 2 (X i j)‖ = 1) (i : Fin d) (f : ℝ) :
    (P i).V ≤ 2*(ballKappa d*(floorRadius (fun i => (P i).y) (4*r) f i)^d) := by
  classical
  let S := univ.filter fun j => ∃ l, 0 < (P i).ν l j
  refine ((P i).stable S (fun j h => mem_filter.mpr ⟨mem_univ _,h⟩)).trans ?_
  have sub : capHull (X i) S + closedBall 0 r ⊆ body (fun i => (P i).y) i + closedBall 0 (4*r) := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨u,hu',v,hv,rfl⟩ := active_hull P hd hr small hu i (fun _ hj => (mem_filter.mp hj).2) hx
    refine ⟨u,hu',v+y,mem_closedBall_zero_iff.mpr ?_,(add_assoc _ _ _).symm⟩
    exact (norm_add_le _ _).trans ((add_le_add (mem_closedBall_zero_iff.mp hv)
      (mem_closedBall_zero_iff.mp hy)).trans_eq (by ring))
  exact mul_le_mul_of_nonneg_left ((measureReal_mono sub
    ((packBody_compact P i).add (isCompact_closedBall _ _)).measure_lt_top.ne).trans
    (floor_volume P (Nat.cast_pos.mp (by linarith : 0 < (d:ℝ))) i f)) (by norm_num)

end PachSelection.Refine
