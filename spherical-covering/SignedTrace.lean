module

public import SignedCross
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-! # Trace and excess of the Gaussian score on one chamber -/
noncomputable section
namespace SphericalCovering.SignedTrace
open Module Real Matrix FrameBudget SignedCross SignedScore SignedSurvival SignedIBP
open scoped RealInnerProductSpace MatrixOrder

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def quad (A : Mat n) (u : Coeff n) := u ⬝ᵥ (A *ᵥ u)

lemma quad_apply (A : Mat n) (u : Coeff n) :
    quad A u = ∑ i, ∑ j, u i * u j * A i j := by
  simp only [quad,dotProduct,mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma quad_nonneg {A : Mat n} (hA : A.PosSemidef) (u : Coeff n) : 0 ≤ quad A u := by
  simpa [quad] using hA.dotProduct_mulVec_nonneg u

lemma quad_add (A D : Mat n) (u : Coeff n) : quad (A+D) u = quad A u + quad D u := by
  rw [quad,add_mulVec,dotProduct_add]; rfl

lemma quad_diag (d u : Coeff n) : quad (diagonal d) u = ∑ i, d i * u i^2 := by
  simp only [quad,dotProduct,mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma quad_one (u : Coeff n) : quad 1 u = ∑ i, u i^2 := by
  simp [quad,dotProduct,sq]

def gap (A : Mat n) (i j : Fin n) := A i i + A j j - A i j - A j i

def delta (i j : Fin n) : Coeff n := Pi.single i 1 - Pi.single j 1

lemma quad_delta (A : Mat n) (i j : Fin n) : quad A (delta i j) = gap A i j := by
  simp only [quad,delta,mulVec_sub,mulVec_single_one,sub_dotProduct,dotProduct_sub,
    single_dotProduct,one_mul,Matrix.col_apply,gap]
  ring

section Sign
variable (C : Chamber (Fin n) E)

lemma J_star : star (J C) = J C := by
  ext i j
  simpa only [Matrix.star_apply,star_trivial] using J_symm C j i

lemma J_delta (i j : Fin n) : J C *ᵥ delta i j = direction C i j := by
  ext k
  simp only [delta,mulVec_sub,mulVec_single_one,Pi.sub_apply,Matrix.col_apply,direction]
  rw [J_symm C k i,J_symm C k j]

lemma quad_direction (A : Mat n) (i j : Fin n) :
    quad A (direction C i j) = gap (J C*A*J C) i j := by
  rw [← quad_delta,← J_delta,quad,quad,← mulVec_mulVec,← mulVec_mulVec,
    dotProduct_mulVec (delta i j),← mulVec_transpose]
  have ht : (J C)ᵀ = J C := Matrix.ext fun k l => J_symm C l k
  rw [ht]

lemma J_L : J C*C.L*J C = C.L := by
  rw [J_mul,Chamber.H,J,C.op_mul,← C.op_ev]
  congr 1
  funext a
  by_cases h : C.ev a = 0
  · simp [h]
  rw [← mul_div_assoc,← sq,sq_abs,sq,mul_div_cancel_right₀ _ h]

private def omitted (a : Fin n) := 1-(|C.ev a|/C.ev a)^2

private lemma omitted_nonneg (a : Fin n) : 0 ≤ omitted C a := by
  unfold omitted
  by_cases h : C.ev a = 0
  · simp [h]
  rw [div_pow,sq_abs,div_self (pow_ne_zero _ h),sub_self]

private lemma J_complement : 1-J C*J C = C.op (omitted C) := by
  rw [J,C.op_mul]
  have he : (1 : Mat n) = C.op (fun _ => 1) := by simp [Chamber.op,C.QQt]
  rw [he]
  ext i j
  simp only [Matrix.sub_apply,Chamber.op_apply,omitted,mul_sub,sub_mul,Finset.sum_sub_distrib,sq]

lemma J_contraction (i j : Fin n) :
    (∑ k, direction C i j k^2) ≤ ∑ k, delta i j k^2 := by
  have hp : (1-J C*J C).PosSemidef := by
    rw [J_complement,Chamber.op]
    exact (Matrix.PosSemidef.diagonal (omitted_nonneg C)).mul_mul_conjTranspose_same C.Q
  have h := quad_nonneg hp (delta i j)
  have he : quad (1-J C*J C) (delta i j) = quad 1 (delta i j)-quad (J C*J C) (delta i j) := by
    simp only [quad,sub_mulVec,dotProduct_sub]
  rw [he,quad_one,quad_delta,sub_nonneg] at h
  rwa [← quad_one,quad_direction,Matrix.mul_one]

lemma direction_bound (i j : Fin n) : (∑ k, direction C i j k^2) ≤ 2 := by
  apply (J_contraction C i j).trans
  rw [← quad_one,quad_delta,gap]
  simp only [Matrix.one_apply,ite_true]
  split_ifs <;> norm_num

lemma quad_G (u : Coeff n) : quad C.G u = ‖∑ i, u i • C.v i‖^2 := by
  rw [quad_apply,← real_inner_self_eq_norm_sq,sum_inner]
  simp only [Chamber.G,of_apply,inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma G_pos : C.G.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg C.G_hermitian fun u => ?_
  simp only [star_trivial]
  change 0 ≤ quad C.G u
  rw [quad_G]
  exact sq_nonneg _

private lemma centered_G (u : Coeff n) (h : ∑ k, u k = 0) :
    quad C.L u = quad C.G u/C.d-∑ k, u k^2 := by
  have he := C.quadratic u
  rw [quad_G]
  simp only [Chamber.centered,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,h,zero_smul,
    sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero] at he
  exact he

lemma G_direction (i j : Fin n) : quad C.G (direction C i j) ≤ 4*C.d := by
  have h₁ := centered_G C _ (direction_zero C i j)
  have h₂ := centered_G C (delta i j) (by simp [delta,Finset.sum_sub_distrib])
  rw [quad_direction,J_L,← quad_delta,h₂] at h₁
  have hd : quad C.G (delta i j) ≤ 4*C.d := by
    rw [quad_G]
    simpa [delta,sub_smul,Finset.sum_sub_distrib,Pi.single_apply,ite_smul] using C.distance_sq i j
  apply le_trans _ hd
  apply (div_le_div_iff_of_pos_right C.hd).mp
  linarith only [h₁,J_contraction C i j]

lemma J_trace {A : Mat n} (hA : A.PosSemidef) : (J C*A*J C).trace ≤ A.trace := by
  have h : 0 ≤ (A*(1-J C*J C)).trace := by
    rw [J_complement,Chamber.op,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
    have hp := hA.conjTranspose_mul_mul_same C.Q
    rw [Matrix.mul_assoc] at hp
    simp only [Matrix.trace,diag_apply,Matrix.mul_diagonal]
    exact Finset.sum_nonneg fun i _ => mul_nonneg hp.diag_nonneg (omitted_nonneg C i)
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,sub_nonneg] at h
  rwa [Matrix.trace_mul_cycle,Matrix.trace_mul_comm]

variable [hn' : NeZero n]

def avg (f : Fin n → Fin n → ℝ) := ∑ ij : Fin n × Fin n, ((n:ℝ)^2)⁻¹ * f ij.1 ij.2

include hn' in
lemma avg_quad {A : Mat n} (hA : A.PosSemidef) :
    avg (fun i j => quad A (direction C i j)) ≤ 2*(A.trace/(n:ℝ)) := by
  let D := J C*A*J C
  have hp : D.PosSemidef := by
    have h := hA.mul_mul_conjTranspose_same (J C)
    rwa [show (J C)ᴴ = J C from J_star C] at h
  have hs : 0 ≤ ∑ i, ∑ j, D i j := by
    simpa only [quad_apply,one_mul] using quad_nonneg hp (fun _ => 1)
  have he : (∑ i, ∑ j, gap D i j) = 2*n*D.trace-2*(∑ i, ∑ j, D i j) := by
    simp only [gap,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j => D j i)]
    simp only [Matrix.trace,diag_apply]
    ring
  simp only [avg,quad_direction,← Finset.mul_sum,Fintype.sum_prod_type]
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn'.out)
  rw [he,← div_eq_inv_mul,div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)]
  rw [show 2*(A.trace/n)*(n:ℝ)^2 = 2*n*A.trace by field_simp]
  exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left (J_trace C hA) (by positivity))

end Sign

section Covariance
variable {C : Chamber (Fin n) E} {B : Basis (Fin n) ℝ E}
  (hs : AngularLoss.Signed (matrix B) 1)

def cov (B : Basis (Fin n) ℝ E) : Mat n := Matrix.of (SignedIBP.C B)

private def fluct (B : Basis (Fin n) ℝ E) (i : Fin n) (w : Coeff n) :=
  w i / mean B 1 i - 1

private lemma fluct_test (B : Basis (Fin n) ℝ E) (i : Fin n) : Test (fluct B i) := by
  change Test (fun w => w i / mean B 1 i - 1)
  simp only [div_eq_mul_inv]
  exact ((Test.coord i).mul (Test.const _)).sub (Test.const _)

include hs

private lemma cov_entry (i j : Fin n) :
    cov B i j = expect B (fun w => fluct B i w * fluct B j w) := by
  have h (k : Fin n) : expect B (fun w => w k/mean B 1 k) = 1 := by
    rw [expect_div]
    exact div_self (mean_pos hs k).ne'
  have ht (k : Fin n) : Test (fun w => w k/mean B 1 k) := by
    simp only [div_eq_mul_inv]
    exact (Test.coord k).mul (Test.const _)
  simp only [cov,of_apply,SignedIBP.C,covariance,fluct,sub_mul,mul_sub,mul_one,one_mul]
  rw [expect_sub hs i (((ht i).mul (ht j)).sub (ht j)) ((ht i).sub (Test.const 1)),
    expect_sub hs i ((ht i).mul (ht j)) (ht j),expect_sub hs i (ht i) (Test.const 1),
    expect_one hs i,h i,h j]
  ring

lemma cov_pos : (cov B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j => ?_) ?_
  · simp only [star_trivial,cov_entry hs,mul_comm]
  intro u
  simp only [star_trivial]
  change 0 ≤ quad (cov B) u
  rw [quad_apply]
  rcases isEmpty_or_nonempty (Fin n) with h|h
  · simp
  obtain ⟨k⟩ := h
  let F := fun i w => u i*fluct B i w
  have hf (i) : Test (F i) := (Test.const _).mul (fluct_test B i)
  have ht : Test (fun w => ∑ i, F i w) := by
    suffices ∀ s : Finset (Fin n), Test (fun w => ∑ k ∈ s, F k w) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (Test.const (n := n) 0)
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i).add ih
  have hh (i) : expect B (fun w => F i w*(∑ j, F j w)) =
      ∑ j, u i*u j*cov B i j := by
    simp only [Finset.mul_sum]
    rw [expect_sum hs k (fun j w => F i w*F j w) (fun j => (hf i).mul (hf j))]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [F,mul_mul_mul_comm (u i) _ (u j),expect_mul,cov_entry hs]
  have h := expect_square_nonneg hs k (fun w => ∑ i, F i w)
  simp only [sq,Finset.sum_mul] at h
  rw [expect_sum hs k (fun i w => F i w*(∑ j, F j w)) (fun i => (hf i).mul ht)] at h
  simpa only [hh] using h

lemma schur_trace {A : Mat n} (hA : A.PosSemidef) :
    (A ⊙ cov B).trace ≤ A.trace := by
  simp only [Matrix.trace,diag_apply,hadamard_apply,cov,of_apply]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right hA.diag_nonneg (C_diagonal hs i)

theorem score_form (hv : C.v = ⇑B) (t : ℝ) (i j : Fin n) :
    ξ C B t i j ^ 2 = (SignedLoss.c n t/C.d)^2 *
      ((∑ k, 1/(t*mean B 1 k)^2 * direction C i j k^2) +
       (quad C.G (direction C i j) + quad (C.G ⊙ cov B) (direction C i j))/t^2) := by
  have h := ξ_form hs C t i j
  let u := direction C i j
  let D := Matrix.diagonal (fun k => 1/mean B 1 k^2)
  have he : ξ C B t i j ^ 2 = (SignedLoss.c n t/C.d/t)^2 * quad (D+(C.G+C.G ⊙ cov B)) u := by
    rw [h,quad_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [D,u,Matrix.add_apply,Matrix.diagonal_apply,Chamber.G,hv,hadamard_apply,cov,
      of_apply,mul_add,mul_one]
  rw [he,quad_add,quad_add,quad_diag,div_pow _ t]
  have hh (k) : 1/(t*mean B 1 k)^2 * u k^2 = (1/mean B 1 k^2 * u k^2)/t^2 := by
    rw [mul_pow,mul_comm (t^2),← div_div,div_mul_eq_mul_div]
  change _ = _ * ((∑ k, 1/(t*mean B 1 k)^2 * u k^2) + _)
  simp only [hh,← Finset.sum_div,u]
  ring

end Covariance

section Scalars

open SignedLoss

private lemma ratio_aux {N K a t : ℝ} {p : Band} (w : SignedCoupling.Data p N t K a)
    (ha : a < 1) : c N t/(1-a) ≤ 1+2*p.r := by
  have hn : 0 < N := by linarith [w.dim]
  have hm : 0 < N-1 := by linarith [w.dim]
  have he := (div_eq_iff hm.ne').mp w.param.symm
  have hkn : K < N := by linarith only [he,mul_lt_mul_of_pos_right ha hm]
  have hk : 1 < K := by
    have hp := w.angle_id
    have hc := c_pos w.dim_pos w.threshold
    have hat : 0 < N*a := by
      rw [hp]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_pos w.t_pos) (mul_nonneg w.angle_range.1 hc.le)
    have hapos := pos_of_mul_pos_right hat hn.le
    linarith only [he,mul_pos hapos hm]
  let k := (N-1)*K/(N-K)
  have hp : 0 < N-K := sub_pos.mpr hkn
  have hk' : 1 < k := by rw [lt_div_iff₀ hp]; nlinarith
  have hk0 : 0 < k := by linarith
  have hq : 0 < N+k-1 := by linarith
  have hA : a = (k-1)/(N+k-1) := by
    rw [eq_div_iff hq.ne',w.param]
    unfold k
    field_simp
    ring
  have hb := (SignedTangent.root_bounds w.dim_pos w.threshold hk hkn w.root (κ := k) rfl).1
  have hx : N*a - 2*(1-a) ≤ t^2 := by
    apply le_trans _ hb
    rw [hA]
    field_simp
    linarith only [hn,sq_nonneg N,mul_pos hn hk0]
  apply le_trans _ (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left w.rho
    (by norm_num : (0:ℝ) ≤ 2)))
  rw [div_le_iff₀ (sub_pos.mpr ha),c]
  field_simp
  linarith only [hx]

def extra (p : Band) (z : ℝ) := 2*√(p.s z)/p.t₂ + p.s z/p.t₂^2

lemma extra_nonneg (p : Band) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ extra p z := by
  have := p.t₂_pos
  unfold extra Band.s
  positivity

lemma M_extra (p : Band) (z : ℝ) : p.M z = p.M 0 + p.factor*extra p z := by
  have h : p.s 0 = 0 := by simp [Band.s]
  rw [Band.M,Band.M,h,sqrt_zero,extra]
  ring

lemma extra_avg (p : Band) {z : Coeff n} {Z : ℝ} (hn : 0 < (n:ℝ)) (hz : ∀ i, 0 ≤ z i)
    (hz' : (∑ i, z i)/n ≤ Z) : (∑ i, extra p (z i))/n ≤ extra p Z := by
  have hw : (∑ _ : Fin n, (n:ℝ)⁻¹) = 1 := by simp [hn.ne']
  have hs (i) : 0 ≤ p.s (z i) := by have := hz i; unfold Band.s; positivity
  have h₁ := avg_sqrt (fun _ : Fin n => (n:ℝ)⁻¹) (fun i => p.s (z i))
    (by intro i; positivity) hw hs
  simp only [← div_eq_inv_mul,← Finset.sum_div] at h₁
  have h₂ : (∑ i, p.s (z i))/n ≤ p.s Z := by
    have he (y : ℝ) : p.s y = 2/p.α^2*y := by unfold Band.s; ring
    simp only [he,← Finset.mul_sum,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hz' (by positivity)
  have h₃ := h₁.trans (sqrt_le_sqrt h₂)
  simp only [extra,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum]
  rw [add_div,div_right_comm,div_right_comm _ (p.t₂^2),mul_div_assoc]
  exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (by norm_num)) p.t₂_pos.le)
    (div_le_div_of_nonneg_right h₂ (sq_nonneg _))

end Scalars

section Estimates
variable {C : Chamber (Fin n) E} {B : Basis (Fin n) ℝ E}
  {p : Band} {a t K Z : ℝ} {z : Coeff n}

def Mi (B : Basis (Fin n) ℝ E) (p : Band) (t : ℝ) (z : Coeff n) :=
  ∀ i, 1/(t*mean B 1 i)^2 ≤ 1+4/p.t₂+2*√(p.s (z i))/p.t₂+p.s (z i)/p.t₂^2

lemma avg_mono {f g : Fin n → Fin n → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    avg f ≤ avg g := Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_left (h ij.1 ij.2)
      (by positivity)

lemma avg_add (f g : Fin n → Fin n → ℝ) :
    avg (fun i j => f i j+g i j) = avg f+avg g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

lemma avg_mul (a : ℝ) (f : Fin n → Fin n → ℝ) :
    avg (fun i j => a*f i j) = a*avg f := by
  simp only [avg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma avg_div (a : ℝ) (f : Fin n → Fin n → ℝ) :
    avg (fun i j => f i j/a) = avg f/a := by
  simp only [avg,← mul_div_assoc,Finset.sum_div]

lemma G_trace (C : Chamber (Fin n) E) : C.G.trace = n := by
  simp [Matrix.trace,Chamber.G,C.unit]

lemma avg_diag (C : Chamber (Fin n) E) (d : Coeff n) (hd : ∀ i, 0 ≤ d i)
    (hn : 0 < (n:ℝ)) :
    avg (fun i j => ∑ k, d k*direction C i j k^2) ≤ 2*((∑ k, d k)/n) := by
  have : NeZero n := ⟨(Nat.cast_pos.mp hn).ne'⟩
  simpa only [quad_diag,trace_diagonal] using avg_quad C (Matrix.PosSemidef.diagonal hd)

variable (hs : AngularLoss.Signed (matrix B) 1) (hv : C.v = ⇑B)
  (w : SignedCoupling.Data p n t K a) (hd : C.d = 1-a)
  (hz : ∀ i, 0 ≤ z i) (hz' : (∑ i, z i)/n ≤ Z) (hmi : Mi B p t z)
include hs hv w hd hz hmi

omit hz in
lemma score_upper (i j : Fin n) :
    ξ C B t i j ^ 2 ≤ (1+2*p.r)^2 *
      ((∑ k, (1+4/p.t₂+extra p (z k))*direction C i j k^2) +
       (quad C.G (direction C i j)+quad (C.G ⊙ cov B) (direction C i j))/p.t₂) := by
  rw [score_form hs hv]
  have hp := add_nonneg (quad_nonneg (G_pos C) (direction C i j))
    (quad_nonneg ((G_pos C).hadamard (cov_pos hs)) (direction C i j))
  have hr : SignedLoss.c n t/C.d ≤ 1+2*p.r := by
    rw [hd]
    exact ratio_aux w (by linarith only [hd,C.hd])
  have hc := SignedLoss.c_pos w.dim_pos w.threshold
  have hdd := C.hd
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) hr _) (add_le_add ?_
    (div_le_div_of_nonneg_left hp p.t₂_pos w.t₂)) (add_nonneg
    (Finset.sum_nonneg fun _ _ => by positivity) (div_nonneg hp (sq_nonneg _))) (sq_nonneg _)
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [extra,← add_assoc]
  exact hmi k

include hz'

/-- Full conditional second moment with the true scalar price at the
chamber's mean loss, not the global upper endpoint. -/
theorem second :
    avg (fun i j => ξ C B t i j ^ 2) ≤ p.M Z := by
  have hn : 0 < (n:ℝ) := by linarith only [w.dim]
  have : NeZero n := ⟨(Nat.cast_pos.mp hn).ne'⟩
  have ht := p.t₂_pos
  have hv₁ := avg_quad C (G_pos C)
  have hv₂ := (avg_quad C ((G_pos C).hadamard (cov_pos hs))).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (schur_trace hs (G_pos C)) hn.le)
      (by norm_num : (0:ℝ) ≤ 2))
  rw [G_trace,div_self hn.ne',mul_one] at hv₁ hv₂
  have hdiag := avg_diag C (fun k => 1+4/p.t₂+extra p (z k))
    (fun k => by have := extra_nonneg p (hz k); positivity) hn
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    add_div,mul_div_cancel_left₀ _ hn.ne'] at hdiag
  have hdiag' := hdiag.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (extra_avg p hn hz hz')) (by norm_num : (0:ℝ) ≤ 2))
  refine (avg_mono (score_upper hs hv w hd hmi)).trans ?_
  rw [avg_mul,avg_add,avg_div,avg_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add hdiag'
    (div_le_div_of_nonneg_right (add_le_add hv₁ hv₂) ht.le)) (sq_nonneg _)).trans_eq ?_
  unfold Band.M Band.factor extra
  ring

/-- Both splits use the same diagonal error. `A` is the Gram matrix in
the large case and the positive spectral excess in the finite case. -/
private lemma split_bound (A : Mat n) (hA : A.PosSemidef) (r : ℝ)
    (hcomp : ∀ i j, quad (C.G ⊙ cov B) (direction C i j) ≤
      2*r + quad (A ⊙ cov B) (direction C i j)) :
    avg (fun i j => max 0 (ξ C B t i j ^ 2 - (p.M 0 + p.factor*r/p.t₂))) ≤
      p.M Z - p.M 0 + p.factor*(A.trace/n)/p.t₂ := by
  have hn : 0 < (n:ℝ) := by linarith only [w.dim]
  have : NeZero n := ⟨(Nat.cast_pos.mp hn).ne'⟩
  have ht := p.t₂_pos
  have hP := hA.hadamard (cov_pos hs)
  have he (i j) : max 0 (ξ C B t i j ^ 2 - (p.M 0 + p.factor*r/p.t₂)) ≤
      (1+2*p.r)^2*((∑ k, extra p (z k)*direction C i j k^2)+
        quad (A ⊙ cov B) (direction C i j)/p.t₂) := by
    apply max_le
    · exact mul_nonneg (sq_nonneg _) (add_nonneg (Finset.sum_nonneg fun k _ =>
        mul_nonneg (extra_nonneg p (hz k)) (sq_nonneg _))
        (div_nonneg (quad_nonneg hP _) ht.le))
    rw [sub_le_iff_le_add]
    apply (score_upper hs hv w hd hmi i j).trans
    have hg := (G_direction C i j).trans (show 4*C.d ≤ 4 by linarith only [hd,w.range.1])
    have hb := mul_le_mul_of_nonneg_left (direction_bound C i j)
      (by positivity : 0 ≤ 1+4/p.t₂)
    simp only [add_mul (1+4/p.t₂),Finset.sum_add_distrib,← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hb (le_refl _))
      (div_le_div_of_nonneg_right (add_le_add hg (hcomp i j)) ht.le)) (sq_nonneg _)).trans_eq
    have hs₀ : p.s 0 = 0 := by simp [Band.s]
    rw [Band.M,hs₀,sqrt_zero,Band.factor]
    ring
  have h₁ := (avg_diag C (fun k => extra p (z k)) (fun k => extra_nonneg p (hz k)) hn).trans
    (mul_le_mul_of_nonneg_left (extra_avg p hn hz hz') (by norm_num : (0:ℝ) ≤ 2))
  have h₂ := (avg_quad C hP).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (schur_trace hs hA) hn.le) (by norm_num : (0:ℝ) ≤ 2))
  apply (avg_mono he).trans
  rw [avg_mul,avg_add,avg_div]
  apply (mul_le_mul_of_nonneg_left (add_le_add h₁ (div_le_div_of_nonneg_right h₂ ht.le))
    (sq_nonneg _)).trans_eq
  rw [M_extra p Z,Band.factor]
  ring

theorem large :
    avg (fun i j => max 0 (ξ C B t i j ^ 2 - p.M 0)) ≤
      p.M Z - p.M 0 + p.factor/p.t₂ := by
  have hn : 0 < (n:ℝ) := by linarith only [w.dim]
  simpa only [G_trace,div_self hn.ne',mul_one,mul_zero,zero_div,add_zero] using
    split_bound hs hv w hd hz hz' hmi C.G (G_pos C) 0 (by intro i j; simp)

end Estimates

section SpectralExcess
variable (C : Chamber (Fin n) E)

def positivePart : Mat n :=
  C.R * diagonal (fun k => max (C.g k-C.d) 0) * star C.R

lemma positivePart_psd : (positivePart C).PosSemidef :=
  (Matrix.PosSemidef.diagonal (fun _ => le_max_right _ _)).mul_mul_conjTranspose_same C.R

lemma positivePart_trace :
    (positivePart C).trace / n = C.excess := by
  rw [positivePart,Matrix.trace_mul_cycle,C.RtR,Matrix.one_mul,trace_diagonal,Chamber.excess,
    Fintype.card_fin]

lemma majorant_psd :
    (diagonal (fun _ => C.d) + positivePart C - C.G).PosSemidef := by
  have hg : C.R * diagonal C.g * star C.R = C.G := by
    simpa only [Chamber.g,Chamber.R,Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id,
      Function.id_comp] using C.G_hermitian.spectral_theorem.symm
  have hd : C.R * diagonal (fun _ => C.d) * star C.R = diagonal (fun _ => C.d) := by
    have he : diagonal (fun _ : Fin n => C.d) = C.d • (1 : Mat n) := by
      ext i j
      simp only [Matrix.diagonal_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,
        mul_one,mul_zero]
    rw [he,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,C.RRt]
  let f := fun k => C.d + max (C.g k-C.d) 0 - C.g k
  have hp : 0 ≤ f := fun k => by
    change 0 ≤ C.d + max (C.g k-C.d) 0 - C.g k
    linarith only [le_max_left (C.g k-C.d) 0]
  have he : C.R * diagonal f * star C.R = diagonal (fun _ => C.d) + positivePart C - C.G := by
    have hf : diagonal f = diagonal (fun _ => C.d) +
        diagonal (fun k => max (C.g k-C.d) 0) - diagonal C.g := by
      rw [Matrix.diagonal_add,Matrix.diagonal_sub]
    rw [hf,Matrix.mul_sub,Matrix.mul_add,Matrix.sub_mul,Matrix.add_mul,hg,hd]
    rfl
  rw [← he]
  exact (Matrix.PosSemidef.diagonal hp).mul_mul_conjTranspose_same C.R

variable {C} {B : Basis (Fin n) ℝ E} (hs : AngularLoss.Signed (matrix B) 1)
include hs

/-- Entrywise multiplication by the normalized covariance preserves
the Loewner majorant. Only the positive spectral part incurs a charge. -/
lemma schur_majorant (hd : C.d ≤ 1) (i j : Fin n) :
    quad (C.G ⊙ cov B) (direction C i j) ≤
      2*1 + quad (positivePart C ⊙ cov B) (direction C i j) := by
  let D := diagonal (fun _ : Fin n => C.d)
  have he : (D + positivePart C - C.G) ⊙ cov B =
      diagonal (fun k => C.d*cov B k k) + positivePart C ⊙ cov B - C.G ⊙ cov B := by
    ext k l
    simp only [D,hadamard_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.diagonal_apply,
      add_mul,sub_mul,ite_mul,zero_mul]
    split <;> simp_all only
  have hp := (majorant_psd C).hadamard (cov_pos hs)
  rw [he] at hp
  have h := quad_nonneg hp (direction C i j)
  have hq (A D : Mat n) (u : Coeff n) : quad (A-D) u = quad A u-quad D u := by
    simp only [quad,sub_mulVec,dotProduct_sub]
  rw [hq,quad_add,quad_diag,sub_nonneg] at h
  refine h.trans (add_le_add ?_ (le_refl _))
  rw [mul_one]
  apply le_trans _ (direction_bound C i j)
  refine Finset.sum_le_sum fun k _ => mul_le_of_le_one_left (sq_nonneg _) ?_
  exact (mul_le_of_le_one_right C.hd.le (C_diagonal hs k)).trans hd

theorem finite {p : Band} {a t K Z u : ℝ} {z : Coeff n} (hv : C.v = ⇑B)
    (w : SignedCoupling.Data p n t K a) (hd : C.d = 1-a)
    (hz : ∀ i, 0 ≤ z i) (hz' : (∑ i, z i)/n ≤ Z) (hmi : Mi B p t z)
    (hk : 3 ≤ K) (hu : K ≤ u) :
    avg (fun i j => max 0 (ξ C B t i j ^ 2 - (p.M 0 + p.factor/p.t₂))) ≤
      p.M Z - p.M 0 + p.factor*((u-1)/(1/p.r-1)+C.t/2+C.x+√C.x)/p.t₂ := by
  have hn : 0 < (n:ℝ) := by linarith only [w.dim]
  have : NeZero n := ⟨(Nat.cast_pos.mp hn).ne'⟩
  have hd' : C.d ≤ 1 := by linarith only [hd,w.range.1]
  have he := split_bound hs hv w hd hz hz' hmi (positivePart C) (positivePart_psd C)
    1 (schur_majorant hs hd')
  rw [mul_one,positivePart_trace] at he
  apply he.trans
  refine add_le_add (le_refl _) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ p.factor_pos.le) p.t₂_pos.le)
  have hk' : K*C.d ≤ (Fintype.card (Fin n):ℝ)*C.k := by
    have hs' := C.scale
    rw [Fintype.card_fin] at hs' ⊢
    have hp := congrArg (fun x : ℝ => n*x) hs'
    simp only [mul_add,← mul_assoc,mul_sub,mul_inv_cancel₀ hn.ne',mul_one] at hp
    have ha := (div_eq_iff (by linarith only [w.dim] : (n:ℝ)-1 ≠ 0)).mp w.param.symm
    linarith only [hp,ha,congrArg (fun x : ℝ => ((n:ℝ)-1)*x) hd,
      mul_le_of_le_one_right (by linarith only [hk] : 0 ≤ K) hd']
  apply C.exceptional_charge hk hk' hd'
  have hr : 1 < 1/p.r := (one_lt_div p.hr).mpr p.hr'
  have hN : 1/p.r ≤ n := by
    rw [div_le_iff₀ p.hr,mul_comm]
    exact (div_le_iff₀ hn).mp w.rho
  rw [hd,sub_sub_cancel,w.param]
  exact (div_le_div_of_nonneg_right (sub_le_sub_right hu 1)
    (by linarith only [w.dim] : 0 ≤ (n:ℝ)-1)).trans
    (div_le_div_of_nonneg_left (by linarith only [hk,hu]) (sub_pos.mpr hr) (sub_le_sub_right hN _))

end SpectralExcess
end SphericalCovering.SignedTrace
end
