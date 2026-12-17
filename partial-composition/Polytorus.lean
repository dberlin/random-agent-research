module
public import Evolution
public import Mathlib.Analysis.Complex.Schwarz
@[expose] public section
namespace PartialComposition.Spectral
open Finset Complex Metric
open scoped Classical ComplexConjugate
noncomputable section
variable {R M : ℝ} {D : ℕ}

theorem mobius (a b : ℂ) (h : ‖a‖<M) (t : ‖b‖≤M) :
    M*‖b-a‖≤‖(M:ℂ)^2-conj a*b‖ ∧ (M:ℂ)^2-conj a*b≠0 := by
  have l := (norm_nonneg a).trans_lt h
  have m : ‖conj a*b‖<‖(M:ℂ)^2‖ := by
    rw [norm_mul,norm_conj,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos l,sq]
    exact (mul_le_mul_of_nonneg_left t (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right h l)
  refine ⟨?_,sub_ne_zero.mpr (fun e => (ne_of_lt m) (congrArg norm e.symm))⟩
  have p : M^2*‖b-a‖^2 ≤ ‖(M:ℂ)^2-conj a*b‖^2 := by
    rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq,normSq_sub,normSq_sub,← ofReal_pow,
      normSq_ofReal,normSq_mul,normSq_conj,re_ofReal_mul,normSq_eq_norm_sq,normSq_eq_norm_sq]
    have y : (conj (conj a*b)).re=(b*conj a).re := by rw [conj_re,mul_comm]
    rw [y]; nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg a) h.le 2))
      (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg b) t 2))]
  rw [← mul_pow] at p; exact le_of_sq_le_sq p (norm_nonneg _)

theorem contract {f : ℂ → ℂ} {u c : ℂ} (h : 0<R) (cl : ‖c‖≤R/2)
    (d : HasDerivAt f u 1) (s : DifferentiableOn ℂ f (Metric.ball 1 R))
    (b : ∀ z ∈ Metric.ball 1 R,‖f z‖≤M) : ‖f 1+c*u‖≤M := by
  apply le_of_forall_gt_imp_ge_of_dense; intro T l
  let a := f 1
  have p : ‖a‖<T := (b _ (mem_ball_self h)).trans_lt l
  have t := (norm_nonneg _).trans_lt p
  let g := fun z => (T:ℂ)*(f z-a)/((T:ℂ)^2-conj a*f z)
  have e (z) (q : z ∈ Metric.ball 1 R) := mobius a (f z) p ((b _ q).trans l.le)
  have n : g 1=0 := by simp [g,a]
  have v : DifferentiableOn ℂ g (Metric.ball 1 R) := by
    intro z q
    exact ((s z q).sub_const _ |>.const_mul _).div
      (((s z q).const_mul _).const_sub _) (e z q).2
  have m := norm_deriv_le_div_of_mapsTo_ball (R₂:=1) v (by
    intro z q; rw [n,mem_closedBall,dist_zero_right]; unfold g
    rw [norm_div,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos t]
    exact (div_le_one (norm_pos_iff.mpr (e z q).2)).mpr (e z q).1) h
  have y : HasDerivAt g ((T:ℂ)*u/((T:ℂ)^2-conj a*a)) 1 := by
    have y := (HasDerivAt.const_mul (T:ℂ) (d.sub_const a)).fun_div
      (HasDerivAt.const_sub ((T:ℂ)^2) (HasDerivAt.const_mul (conj a) d)) (e 1 (mem_ball_self h)).2
    have nz : (T:ℂ)^2-conj a*a≠0 := (e 1 (mem_ball_self h)).2
    convert y using 1
    dsimp only [a] at *; rw [sub_self,mul_zero,zero_mul,sub_zero]; field_simp
  have w : 0<T^2-‖a‖^2 := by nlinarith [norm_nonneg a]
  rw [y.deriv,conj_mul',← ofReal_pow,← ofReal_pow,← ofReal_sub,norm_div,norm_mul,
    norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos t,abs_of_pos w] at m
  have j := (div_le_div_iff₀ w h).mp m
  have f' : R*‖u‖ ≤ 2*(T-‖a‖) := by
    apply le_of_mul_le_mul_left _ t; nlinarith [sq_nonneg (T-‖a‖)]
  refine (norm_add_le _ _).trans ?_; rw [norm_mul]
  change ‖a‖+_ ≤ T; linarith [mul_le_mul_of_nonneg_right cl (norm_nonneg u)]

theorem annular {f : ℂ → ℂ} (h : 0<R) (d : ∀ z : ℂ,z≠0 → DifferentiableAt ℂ f z)
    (b : ∀ z : ℂ,‖z‖=R ∨ ‖z‖=R⁻¹ → ‖f z‖≤M) (z : ℂ) (l : R⁻¹≤‖z‖) (t : ‖z‖≤R) :
    ‖f z‖≤M := by
  let S := closedBall (0:ℂ) R ∩ (Metric.ball 0 R⁻¹)ᶜ
  have e : IsClosed S := isClosed_closedBall.inter isOpen_ball.isClosed_compl
  have m : DifferentiableOn ℂ f S := by
    intro w a; refine (d w ?_).differentiableWithinAt
    rintro rfl; exact a.2 (mem_ball_self (inv_pos.mpr h))
  apply norm_le_of_forall_mem_frontier_norm_le (U:=S) (isBounded_closedBall.subset Set.inter_subset_left)
    ⟨m,e.closure_eq.symm ▸ m.continuousOn⟩
  · intro w p; apply b; rcases frontier_inter_subset _ _ p with j|j
    · left; simpa only [frontier_closedBall _ h.ne',mem_sphere,dist_zero_right] using j.1
    · right; simpa only [frontier_compl,frontier_ball _ (inv_pos.mpr h).ne',mem_sphere,dist_zero_right] using j.2
  · rw [e.closure_eq]; simpa [S,mem_closedBall,mem_ball] using And.intro t l

variable {ι : Type} [Fintype ι]

def ray (w : ι → ℂ) (s : ι → Bool) (z : ℂ) (i : ι) := w i*(if s i then z else z⁻¹)

omit [Fintype ι] in
theorem boundary {F : (ι → ℂ) → ℂ} (h : 1≤R)
    (ord : ∀ w s,Order D (fun z => F (ray w s z))) (bound : ∀ u,(∀ i,‖u i‖=1) → ‖F u‖≤1)
    (v : ι → ℂ) (b : ∀ i,‖v i‖=R ∨ ‖v i‖=R⁻¹) : ‖F v‖≤R^D := by
  have t : 0<R := by linarith
  let s := fun i => decide (‖v i‖=R⁻¹)
  let w := fun i => if s i then v i*R else v i/R
  have l : ∀ i,‖w i‖=1 := by
    intro i; unfold w s; split
    · rename_i e; simp only [decide_eq_true_eq] at e
      rw [norm_mul,e,norm_real,Real.norm_eq_abs,abs_of_pos t,inv_mul_cancel₀ t.ne']
    · rename_i e; simp only [decide_eq_true_eq] at e
      rw [norm_div,(b i).resolve_right e,norm_real,Real.norm_eq_abs,abs_of_pos t,div_self t.ne']
  have nr : (R:ℂ)≠0 := by exact_mod_cast t.ne'
  have e : ray w s (R:ℂ)⁻¹=v := by
    ext1 i; unfold ray w; split <;> field_simp
  obtain ⟨p,q⟩ := ord w s
  have j : ‖p.eval (R:ℂ)⁻¹‖≤1 := by
    apply Disk.inside (R:=1) one_pos
    · intro z g
      rw [q z (norm_ne_zero_iff.mp (g ▸ one_ne_zero)),norm_mul,norm_pow,g,one_pow,one_mul]
      exact bound _ (by intro i; unfold ray; rw [norm_mul,l]; split <;> simp [g])
    · rw [norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos t]; exact inv_le_one_of_one_le₀ h
  dsimp only at q
  rw [q _ (inv_ne_zero nr),e,norm_mul,norm_pow,norm_inv,norm_real,Real.norm_eq_abs,
    abs_of_pos t,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one] at j
  exact j

theorem polytorus {F : (ι → ℂ) → ℂ} (h : 1≤R)
    (ord : ∀ w s,Order D (fun z => F (ray w s z))) (bound : ∀ u,(∀ i,‖u i‖=1) → ‖F u‖≤1)
    (d : ∀ (u : ι → ℂ) i z,z≠0 → DifferentiableAt ℂ (fun a => F (Function.update u i a)) z)
    (u : ι → ℂ) (b : ∀ i,R⁻¹≤‖u i‖ ∧ ‖u i‖≤R) : ‖F u‖≤R^D := by
  have t : 0<R := by linarith
  suffices ∀ S : Finset ι,∀ v : ι → ℂ,(∀ i ∈ S,R⁻¹≤‖v i‖ ∧ ‖v i‖≤R) →
      (∀ i ∉ S,‖v i‖=R ∨ ‖v i‖=R⁻¹) → ‖F v‖≤R^D from this univ u (fun i _ => b i) (by simp)
  intro S; induction S using Finset.induction_on with
  | empty => exact fun v _ e => boundary h ord bound v (by simpa using e)
  | @insert i S l ih =>
    intro v a e
    have j := a i (mem_insert_self ..)
    have y := annular t (d v i) (M:=R^D) (fun z p => ih (Function.update v i z) (by
      intro r q; rw [Function.update_of_ne (show r≠i by rintro rfl; contradiction)]
      exact a r (mem_insert_of_mem q)) (by
      intro r q; by_cases g : r=i
      · simpa [g] using p
      · rw [Function.update_of_ne g]; exact e r (by simp [g,q]))) (v i) j.1 j.2
    simpa using y

#print axioms contract
#print axioms polytorus
end
end PartialComposition.Spectral
