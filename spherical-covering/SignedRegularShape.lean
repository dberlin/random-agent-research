module

public import SignedRegularMoments

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedRegularShape
open SignedTangent Real Set Filter AngularLoss
open SignedRegularMoments hiding J
open SignedRegularCone hiding H

/-! The upper and lower barriers for the Mills ratio control the first
kernel. One further rational lower barrier controls the second kernel,
without interchanging differentiation and an improper integral. -/

section Mills
variable {n m x : ℝ}

private def top (n m z : ℝ) := m*z*(5*n+(m-3)*z^2)
private def bot (n m z : ℝ) := 3*n^2+6*(m-1)*n*z^2+(m-1)*(m-3)*z^4

private lemma bot_pos (hn : 0 < n) (hm : 3 < m) (z : ℝ) : 0 < bot n m z := by
  have h₁ : 0 < m-1 := by linarith
  have h₂ : 0 < m-3 := by linarith
  unfold bot
  positivity

private lemma barrier_deriv (hn : 0 < n) (hm : 3 < m) (hx : x ∈ band n) :
    HasDerivAt (fun z => J n m z*(top n m z/bot n m z) - q n m z)
      (24*n^2*rad n x^2*f n m x / bot n m x^2) x := by
  have hp : 0 < m := by linarith
  have hm' : 2 < m := by linarith
  have hd := hasDerivAt_id' x
  have ht := (hd.const_mul m).fun_mul (((hd.pow 2).const_mul (m-3)).const_add (5*n))
  have hb := (((hd.pow 2).const_mul (6*(m-1)*n)).const_add (3*n^2)).fun_add
    ((hd.pow 4).const_mul ((m-1)*(m-3)))
  have hd₀ : 0 < bot n m x := bot_pos hn hm x
  refine (((J_deriv hn hm' hx).fun_mul (ht.fun_div hb hd₀.ne')).fun_sub
    (q_deriv n x hm')).congr_deriv ?_
  simp only [Pi.pow_apply,J,bot] at hd₀ ⊢
  have hm₃ : 0 < m-3 := by linarith
  have hm₁ : 0 < m-1 := by linarith
  field_simp
  unfold rad
  ring

/-- A third Mills barrier, with residual `24 n² (n-x²)² f / bot²`. -/
theorem third_barrier (hn : 0 < n) (hm : 3 < m) (hx : x ∈ band n) :
    m*x*(5*n+(m-3)*x^2) ≤ (3*n^2+6*(m-1)*n*x^2+(m-1)*(m-3)*x^4)*R n m x := by
  let g := fun z => J n m z*(top n m z/bot n m z) - q n m z
  have hm' : 2 < m := by linarith
  have hc : Continuous g := by
    have ht : Continuous (top n m) := by unfold top; fun_prop
    have hb : Continuous (bot n m) := by unfold bot; fun_prop
    exact ((J_cont n hm').mul (ht.div hb (fun z => (bot_pos hn hm z).ne'))).sub (q_cont n hm')
  have ht (z : ℝ) (hz : z ∈ interior (Icc x (√n))) := by
    rw [interior_Icc] at hz
    exact (show z ∈ band n from ⟨hx.1.trans hz.1,hz.2⟩)
  have hi : MonotoneOn g (Icc x (√n)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
    · intro z hz
      exact (barrier_deriv hn hm (ht z hz)).differentiableAt.differentiableWithinAt
    intro z hz
    have hf := f_pos (m := m) hn (ht z hz)
    change 0 ≤ deriv (fun u => J n m u*(top n m u/bot n m u)-q n m u) z
    rw [(barrier_deriv hn hm (ht z hz)).deriv]
    positivity
  have hle := hi (left_mem_Icc.mpr hx.2.le) (right_mem_Icc.mpr hx.2.le) hx.2.le
  unfold g at hle
  rw [show J n m (√n) = 0 by simp [J,rad,sq_sqrt hn.le],
    show q n m (√n) = 0 by simp [q],zero_mul,sub_zero,sub_nonpos,← mul_div_assoc,
    div_le_iff₀ (bot_pos hn hm x)] at hle
  change top n m x ≤ bot n m x * (q n m x / J n m x)
  rw [← mul_div_assoc,le_div_iff₀ (J_pos hn hm' hx)]
  linarith only [hle]

private def r₂ (n m x : ℝ) := m*((n+(m+1)*x^2)*R n m x-(m+2)*x)/rad n x^2

private lemma first_pos (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) (h₀ : 0 < x) :
    0 < R n m x + x*Rp n m x := by
  have hr := rad_pos hn hx
  have hm₁ : 0 < m-1 := by linarith
  have hm₀ : 0 < m := by linarith
  have hi : 0 < n+(m-1)*x^2 := by positivity
  have hj : 0 < n+(m+1)*x^2 := by positivity
  apply pos_of_mul_pos_left (b := rad n x) _ hr.le
  apply pos_of_mul_pos_left (b := n+(m+1)*x^2) _ hj.le
  unfold Rp
  field_simp
  have hh := mul_lt_mul_of_pos_left hr h₀
  have hq := mul_le_mul_of_nonneg_left (R_lower hn hm hx) hi.le
  unfold rad at *
  linarith only [hh,hq]

private lemma second_le (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) (h₀ : 0 < x) :
    2*Rp n m x + x*r₂ n m x ≤ 0 := by
  have hr := rad_pos hn hx
  have hp : 0 < m := by linarith
  have hq := R_upper hn hm hx h₀
  unfold Rp r₂
  field_simp
  unfold rad
  linarith only [hq,mul_le_mul_of_nonneg_left hq hp.le]

private lemma third_le (hn : 0 < n) (hm : 3 < m) (hx : x ∈ band n) :
    0 ≤ 3*(R n m x+x*Rp n m x) + x*(2*Rp n m x+x*r₂ n m x) := by
  have hr := rad_pos hn hx
  unfold Rp r₂
  field_simp
  unfold rad
  linarith only [third_barrier hn hm hx]

end Mills

variable {p : ℕ} {K k v : ℝ} (h : Range p K)
local notation "N" => (p+1:ℕ)
local notation "a" => regularA N K
local notation "d" => regularD N K
local notation "I₀" => Set.Icc (1:ℝ) (p:ℝ)
local notation "X₀" => X p K
local notation "G₀" => G p K
local notation "H₀" => SignedRegularCone.H p K

def rate (p : ℕ) (K v : ℝ) :=
  let n := (p+1:ℕ)
  regularD n K / (2*((p:ℝ)*regularA n K + regularD n K*v))
local notation "c" => rate p K

include h

private lemma rate_pos (hv : 0 < v) : 0 < c v := by
  have hd := h.hd
  have ha := h.ha
  unfold rate
  positivity

lemma rate_bound (hk : 0 < k) (hk' : k ≤ K) (hv : 1 ≤ v) : c v ≤ 1/(2*k) := by
  have hd := h.hd
  have ha := h.ha
  have hv' := zero_lt_one.trans_le hv
  have hp := h.hp
  have hh : (p:ℝ)*a = K-1 := by
    have hr := h.row
    push_cast at hr
    have he := h.da
    push_cast at he ⊢
    linarith only [hr,he]
  unfold rate
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hk' hd.le,
    mul_le_mul_of_nonneg_left hv hd.le,hh,
    mul_nonneg (sub_nonneg.mpr h.lower.le) (show 0 ≤ 1-d by linarith [h.da])]

private lemma rate_deriv (hv : 0 < v) : HasDerivAt c (-2*c v^2) v := by
  have hd := h.hd
  have ha := h.ha
  have hr := ((((hasDerivAt_id' v).const_mul d).const_add ((p:ℝ)*a)).const_mul 2)
  refine ((hasDerivAt_const v d).div hr (by positivity)).congr_deriv ?_
  unfold rate
  field_simp
  ring

lemma X_pos (hv : 0 < v) : 0 < X₀ v := by
  have hd := h.hd
  have ha := h.ha
  have hp := h.hp
  unfold X
  positivity

lemma X_deriv (hv : 0 < v) : HasDerivAt X₀ (-c v * X₀ v) v := by
  have hd := h.hd
  have ha := h.ha
  have hp := h.hp
  have hx := X_pos h hv
  have h₁ := (hasDerivAt_const v ((N:ℝ)*a^2)).div
    ((((hasDerivAt_id' v).const_mul d).div_const (p:ℝ)).const_add a) (by positivity)
  refine (h₁.sqrt (by simp only [Pi.div_apply]; positivity)).congr_deriv ?_
  simp only [Pi.div_apply]
  change _ / (2 * X₀ v) = _
  rw [div_eq_iff (by positivity)]
  have hr : -c v * X₀ v * (2*X₀ v) = -2*c v*X₀ v^2 := by ring
  rw [hr,X_sq h hv.le]
  unfold rate
  field_simp
  ring

private lemma X_second (hv : 0 < v) :
    HasDerivAt (fun t => -c t*X₀ t) (3*c v^2*X₀ v) v := by
  refine (((rate_deriv h hv).neg).mul (X_deriv h hv)).congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-! Derivative transfer. For either kernel, if `g` is its derivative
in x, the curvature reduces to `0 ≤ x g' ≤ -3 g`. -/
private structure Curve (p : ℕ) (k : ℝ) (u : ℝ → ℝ) : Prop where
  diff : ∀ v ∈ Set.Icc (1:ℝ) p, DifferentiableAt ℝ u v
  diff' : ∀ v ∈ Set.Icc (1:ℝ) p, DifferentiableAt ℝ (deriv u) v
  slope : ∀ v ∈ Set.Icc (1:ℝ) p, 0 < deriv u v
  conc : ∀ v ∈ Set.Icc (1:ℝ) p, deriv (deriv u) v ≤ 0
  bound : ∀ v ∈ Set.Icc (1:ℝ) p, -(3/(2*k))*deriv u v ≤ deriv (deriv u) v

private lemma chain_rule (hk : 0 < k) (hk' : k ≤ K) {u g : ℝ → ℝ}
    (du : ∀ v, 0 < v → HasDerivAt u (g (X₀ v) * (-c v * X₀ v)) v)
    (dg : ∀ x ∈ band N, 0 < x → ∃ b, HasDerivAt g b x ∧ g x < 0 ∧ 0 ≤ b ∧
      3*g x+x*b ≤ 0) : Curve p k u := by
  have aux (v : ℝ) (hv : v ∈ I₀) :
      DifferentiableAt ℝ (deriv u) v ∧ 0 < deriv u v ∧ deriv (deriv u) v ≤ 0 ∧
      -(3/(2*k))*deriv u v ≤ deriv (deriv u) v := by
    have hv' := zero_lt_one.trans_le hv.1
    have hc := rate_pos h hv'
    have hx := X_pos h hv'
    obtain ⟨b,hb,hg,hb₀,hb₁⟩ := dg _ (X_band h hv'.le) hx
    have hh : HasDerivAt (deriv u) ((3*g (X₀ v)+X₀ v*b)*(c v^2*X₀ v)) v := by
      refine HasDerivAt.congr_of_eventuallyEq
        (((hb.comp v (X_deriv h hv')).mul (X_second h hv')).congr_deriv ?_) ?_
      · simp only [Function.comp_apply]; ring
      filter_upwards [lt_mem_nhds hv'] with x hx'
      exact (du x hx').deriv
    refine ⟨hh.differentiableAt,?_⟩
    rw [hh.deriv,(du v hv').deriv]
    have hs := mul_pos_of_neg_of_neg hg (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hx)
    refine ⟨hs,mul_nonpos_of_nonpos_of_nonneg hb₁ (by positivity),?_⟩
    have ht := mul_le_mul_of_nonneg_right (rate_bound h hk hk' hv.1) hs.le
    rw [show 3/(2*k) = 3*(1/(2*k)) by ring]
    linarith only [ht,mul_nonneg hb₀ (sq_nonneg (c v*X₀ v))]
  exact ⟨fun _ hv => (du _ (zero_lt_one.trans_le hv.1)).differentiableAt,
    fun v hv => (aux v hv).1,fun v hv => (aux v hv).2.1,
    fun v hv => (aux v hv).2.2.1,fun v hv => (aux v hv).2.2.2⟩

omit h in
private lemma G_formula {n : ℕ} (hn : 3 < (n:ℝ)) {x : ℝ} (hx : x ∈ band n) :
    angularM n x = (n:ℝ)/(n-1)*R n (n-1) x := by
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 0 < (n:ℝ)-1 := by linarith
  have hf := f_pos (m := (n:ℝ)-1) hp hx
  have hr := rad_pos hp hx
  rw [R,← angular_tail_mass hn hx,J,angularTailWeight]
  field_simp

private def g₁ (n x : ℝ) := n/(n-1) * Rp n (n-1) x

private def h₁ (n x : ℝ) := -((n-1)/n) * (R n n x + x*Rp n n x)

private lemma G_deriv (hv : 0 < v) :
    HasDerivAt G₀ (g₁ N (X₀ v) * (-c v * X₀ v)) v := by
  have hm : 2 < (N:ℝ)-1 := by linarith [h.dim]
  have he := (R_deriv h.hn hm (X_band h hv.le)).const_mul ((N:ℝ)/(N-1))
  refine HasDerivAt.congr_of_eventuallyEq (he.comp v (X_deriv h hv)) ?_
  filter_upwards [lt_mem_nhds hv] with x hx
  exact G_formula h.dim (X_band h (le_of_lt hx))

private lemma H_deriv (hv : 0 < v) :
    HasDerivAt H₀ (h₁ N (X₀ v) * (-c v * X₀ v)) v := by
  have hm : 2 < (N:ℝ) := by linarith [h.dim]
  let f := fun x => 1-((N:ℝ)-1)/N*(x*R N N x)
  have he : HasDerivAt f (h₁ N (X₀ v)) (X₀ v) := by
    refine ((((hasDerivAt_id' (X₀ v)).fun_mul (R_deriv h.hn hm (X_band h hv.le))).const_mul
      (((N:ℝ)-1)/N)).const_sub 1).congr_deriv ?_
    unfold h₁
    ring
  refine HasDerivAt.congr_of_eventuallyEq (he.comp v (X_deriv h hv)) ?_
  filter_upwards [lt_mem_nhds hv] with x hx
  simp only [SignedRegularCone.H,L_formula,Function.comp_apply,f]
  rw [mul_div_cancel_left₀ _ (H_pos h.dim (X_band h (le_of_lt hx))).ne']
  ring

private lemma G_curve (hk : 0 < k) (hk' : k ≤ K) : Curve p k G₀ := by
  have hp : 0 < (N:ℝ) := h.hn
  have hm : 2 < (N:ℝ)-1 := by linarith [h.dim]
  have ha : 0 < (N:ℝ)-1 := by linarith
  have ht := div_pos hp ha
  apply chain_rule h hk hk' (fun _ hv => G_deriv h hv)
  intro x hx h₀
  have hc : 0 ≤ r₂ N (N-1) x := div_nonneg
    (mul_nonneg ha.le (sub_nonneg.mpr (R_lower hp hm hx))) (sq_nonneg _)
  refine ⟨_,(Rp_deriv hp hm hx).const_mul ((N:ℝ)/(N-1)),
    mul_neg_of_pos_of_neg ht (Rp_neg hp hm hx),mul_nonneg ht.le hc,?_⟩
  change 3*((N:ℝ)/(N-1)*Rp N (N-1) x) + x*((N:ℝ)/(N-1)*r₂ N (N-1) x) ≤ 0
  linarith only [mul_nonpos_of_nonneg_of_nonpos ht.le (second_le hp hm hx h₀),
    mul_neg_of_pos_of_neg ht (Rp_neg hp hm hx)]

private lemma H_curve (hk : 0 < k) (hk' : k ≤ K) : Curve p k H₀ := by
  have hp : 0 < (N:ℝ) := h.hn
  have hm : 2 < (N:ℝ) := by linarith [h.dim]
  have ht := div_pos (by linarith : 0 < (N:ℝ)-1) hp
  apply chain_rule h hk hk' (fun _ hv => H_deriv h hv)
  intro x hx h₀
  have hd : HasDerivAt (h₁ N) (-(((N:ℝ)-1)/N)*(2*Rp N N x+x*r₂ N N x)) x := by
    refine (((R_deriv hp hm hx).fun_add ((hasDerivAt_id' x).fun_mul
      (Rp_deriv hp hm hx))).const_mul (-(((N:ℝ)-1)/N))).congr_deriv ?_
    unfold r₂
    ring
  refine ⟨_,hd,mul_neg_of_neg_of_pos (neg_neg_of_pos ht) (first_pos hp hm hx h₀),
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht.le) (second_le hp hm hx h₀),?_⟩
  unfold h₁
  linarith only [mul_nonneg ht.le (third_le hp h.dim hx)]

lemma slope_bound (hk : 0 < k) (hk' : k ≤ K) : deriv G₀ 1 ≤ G₀ 1/(2*k) := by
  have hm : 2 < (N:ℝ)-1 := by linarith [h.dim]
  have hc := rate_pos h zero_lt_one
  have hp := div_pos h.hn (show 0 < (N:ℝ)-1 by linarith)
  have hx := X_band h zero_le_one
  have h₁ := first_pos h.hn hm hx (X_pos h zero_lt_one)
  have hg := ConeTransfer.mass_pos_ray h.dim hx
  have hs := mul_le_mul_of_nonneg_right (rate_bound h hk hk' le_rfl) hg.le
  rw [(G_deriv h zero_lt_one).deriv]
  unfold G g₁
  rw [G_formula h.dim hx] at hs ⊢
  rw [show (1:ℝ)/(2*k) = (2*k)⁻¹ by ring] at hs
  rw [div_eq_mul_inv _ (2*k)]
  linarith only [hs,mul_pos (mul_pos hp hc) h₁]

/-- Both shape inequalities on the entire interval of possible V.
There are no asymptotic restrictions on dimension or tilt. -/
theorem shape (hk : 0 < k) (hk' : k ≤ K) : Shape p K k := by
  have g := G_curve h hk hk'
  have j := H_curve h hk hk'
  exact ⟨hk,g.diff,j.diff,g.slope,j.slope,g.diff',j.diff',j.conc,g.conc,g.bound,j.bound,
    slope_bound h hk hk'⟩

/-- No shape hypotheses need be included in the finite A certificates. -/
theorem testA (hk : 0 < k) (hk' : k ≤ K) {S B C δ : ℝ}
    (square : Certificate p K (sq S) B)
    (cube : Certificate p K (leftCube S) C)
    (sign : 0 ≤ 1+δ)
    (check : 1+lossA B C ≤ (1+δ)*(1-sigma k*B)) : Test p K δ :=
  .caseA (shape h hk hk') square cube sign check

theorem testB (hk : 0 < k) (hk' : k ≤ K) {S B C J b δ : ℝ} {R : ℝ → ℝ}
    (square : Certificate p K (sq S) B)
    (weighted : Certificate p K R C)
    (window : S ∈ Set.Icc (1:ℝ) 2)
    (cont : ContinuousOn R I₀)
    (coef : 0 ≤ J) (budget : 0 ≤ C) (pos : 0 < b)
    (curvature : b ≤ exp (-(1/2)) * SignedRegularMoments.speed p K 2 ^ 2 / 2)
    (major : ∀ v ∈ I₀, F p K v ≤ F p K S*(1-SignedRegularMoments.speed p K S*(v-S)+J*R v))
    (sign : 0 ≤ 1+δ)
    (check : 1+lossB (J*C) b ≤ (1+δ)*(1-sigma k*B)) : Test p K δ :=
  .caseB (shape h hk hk') square weighted window cont coef budget pos curvature major sign check

/-! Fourth-order envelope for B. The Taylor remainder is estimated in
twelve equal displacement intervals. -/
local notation "λ₀" => ((p:ℝ)*a)
local notation "g₀" => SignedRegularMoments.speed p K
local notation "F₀" => F p K

def xRate (p : ℕ) (K v : ℝ) := 2*rate p K v

def yRate (p : ℕ) (K v : ℝ) := 1/((p:ℝ)*regularA (p+1:ℕ) K + v)

def ratio2 (p : ℕ) (K v : ℝ) :=
  let g := SignedRegularMoments.speed p K v
  g*(g+(xRate p K v+yRate p K v))

def ratio3 (p : ℕ) (K v : ℝ) :=
  let g := SignedRegularMoments.speed p K v
  let x := xRate p K v
  let y := yRate p K v
  g*(g^2 + 3*g*(x+y) + (x+y)^2 + (x^2+y^2))

def ratio4 (p : ℕ) (K v : ℝ) :=
  let g := SignedRegularMoments.speed p K v
  let x := xRate p K v
  let y := yRate p K v
  g*(g^3 + 6*g^2*(x+y) + g*(7*(x+y)^2+4*(x^2+y^2)) +
    (x+y)^3 + 3*(x+y)*(x^2+y^2) + 2*(x^3+y^3))

local notation "x₀" => xRate p K
local notation "y₀" => yRate p K
local notation "r2" => ratio2 p K
local notation "r3" => ratio3 p K
local notation "r4" => ratio4 p K

omit h in
private lemma xRate_eq (v : ℝ) : x₀ v = d/(λ₀+d*v) := by
  unfold xRate rate
  dsimp only
  rw [← mul_div_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

private lemma g_pos (hv : 0 < v) : 0 < g₀ v := by
  have hp := h.hp
  have ha := h.ha
  have hd := h.hd
  unfold SignedRegularMoments.speed
  positivity

private lemma x_pos (hv : 0 < v) : 0 < x₀ v := mul_pos (by norm_num) (rate_pos h hv)
private lemma y_pos (hv : 0 < v) : 0 < y₀ v := by
  have ha := h.ha
  unfold yRate
  positivity

lemma ratio2_pos (hv : 0 < v) : 0 < r2 v := by
  have := g_pos h hv
  have := x_pos h hv
  have := y_pos h hv
  unfold ratio2
  positivity

lemma ratio3_pos (hv : 0 < v) : 0 < r3 v := by
  have := g_pos h hv
  have := x_pos h hv
  have := y_pos h hv
  unfold ratio3
  positivity

lemma ratio4_pos (hv : 0 < v) : 0 < r4 v := by
  have := g_pos h hv
  have := x_pos h hv
  have := y_pos h hv
  unfold ratio4
  positivity

private lemma g_deriv (hv : 0 < v) : HasDerivAt g₀ (-g₀ v*(x₀ v+y₀ v)) v := by
  have hd := h.hd
  have hl := mul_pos h.hp h.ha
  have hi := hasDerivAt_id' v
  have h₁ := (hasDerivAt_const v λ₀).div ((hi.const_mul d).const_add λ₀) (by positivity)
  have h₂ := (hasDerivAt_const v λ₀).div (hi.const_add λ₀) (by positivity)
  exact ((h₁.mul h₂).div_const 2).congr_deriv (by
    simp only [Pi.div_apply,SignedRegularMoments.speed,xRate_eq,yRate]
    field_simp
    ring)

private lemma x_deriv (hv : 0 < v) : HasDerivAt x₀ (-(x₀ v)^2) v :=
  ((rate_deriv h hv).const_mul 2).congr_deriv (by unfold xRate; ring)

private lemma y_deriv (hv : 0 < v) : HasDerivAt y₀ (-(y₀ v)^2) v := by
  have hl := mul_pos h.hp h.ha
  refine ((hasDerivAt_const v (1:ℝ)).div ((hasDerivAt_id' v).const_add λ₀)
    (by positivity)).congr_deriv ?_
  unfold yRate
  field_simp
  ring

lemma ratio4_anti {u : ℝ} (hu : 0 < u) (huv : u ≤ v) : r4 v ≤ r4 u := by
  have hv := hu.trans_le huv
  have hx := x_pos h hv
  have hy := y_pos h hv
  have hg := g_pos h hv
  have hd := h.hd
  have ha := h.ha
  have hl := mul_pos h.hp ha
  have hx' : x₀ v ≤ x₀ u := by
    rw [xRate_eq,xRate_eq]
    exact div_le_div_of_nonneg_left hd.le (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left huv hd.le) _)
  have hy' : y₀ v ≤ y₀ u := div_le_div_of_nonneg_left zero_le_one (by positivity)
    (add_le_add_right huv _)
  have hx₁ := x_pos h hu
  have hy₁ := y_pos h hu
  have hg₁ := g_pos h hu
  have hg' : g₀ v ≤ g₀ u := by
    unfold SignedRegularMoments.speed
    dsimp only
    gcongr
  unfold ratio4
  dsimp only
  gcongr

private lemma second (hv : 0 < v) : HasDerivAt (deriv F₀) (r2 v*F₀ v) v := by
  simpa only [ratio2,xRate_eq,yRate] using F_second h hv

private lemma third (hv : 0 < v) : HasDerivAt (fun x => r2 x*F₀ x) (-r3 v*F₀ v) v := by
  have dg := g_deriv h hv
  have dd := (x_deriv h hv).fun_add (y_deriv h hv)
  refine (((dg.fun_mul (dg.fun_add dd)).fun_mul (F_deriv h hv))).congr_deriv ?_
  unfold ratio3
  ring

private lemma fourth (hv : 0 < v) : HasDerivAt (fun x => -r3 x*F₀ x) (r4 v*F₀ v) v := by
  have dg := g_deriv h hv
  have dx := x_deriv h hv
  have dy := y_deriv h hv
  have dd := dx.fun_add dy
  have de := (dx.pow 2).fun_add (dy.pow 2)
  have dr := dg.fun_mul ((((dg.pow 2).fun_add ((dg.const_mul 3).fun_mul dd)).fun_add
    (dd.pow 2)).fun_add de)
  refine (dr.neg.fun_mul (F_deriv h hv)).congr_deriv ?_
  simp only [ratio4,Pi.neg_apply,Pi.pow_apply]
  ring

private def jet (p : ℕ) (K v x : ℝ) :=
  F p K x + (v-x)*deriv (F p K) x + (v-x)^2/2*(ratio2 p K x * F p K x) +
    (v-x)^3/6*(-ratio3 p K x * F p K x)

private lemma jet_deriv {x : ℝ} (hx : 0 < x) (v : ℝ) :
    HasDerivAt (jet p K v) ((v-x)^3/6*(r4 x * F₀ x)) x := by
  have h₁ := (F_deriv h hx).differentiableAt.hasDerivAt
  have hd := (hasDerivAt_id' x).const_sub v
  refine (((h₁.fun_add (hd.fun_mul (second h hx))).fun_add
    (((hd.pow 2).div_const 2).fun_mul (third h hx))).fun_add
    (((hd.pow 3).div_const 6).fun_mul (fourth h hx))).congr_deriv ?_
  simp only [Pi.pow_apply]
  ring

private def seg (S v t : ℝ) := (1-t)*S+t*v

omit h in
private lemma seg_mem {S t : ℝ} (hS : S ∈ I₀) (hv : v ∈ I₀) (ht : t ∈ Icc (0:ℝ) 1) :
    seg S v t ∈ I₀ :=
  (convex_Icc (1:ℝ) (p:ℝ)) hS hv (sub_nonneg.mpr ht.2) ht.1 (by ring)

private lemma path_deriv {S t : ℝ} (ht : 0 < seg S v t) :
    HasDerivAt (fun u => jet p K v (seg S v u))
      (((1-t)^3/6*(v-S)^4)*(r4 (seg S v t)*F₀ (seg S v t))) t := by
  have hd := hasDerivAt_id' t
  have hs : HasDerivAt (seg S v) (v-S) t :=
    ((((hd.const_sub 1).mul_const S).fun_add (hd.mul_const v))).congr_deriv (by ring)
  refine ((jet_deriv h ht v).comp t hs).congr_deriv ?_
  rw [show v-seg S v t = (1-t)*(v-S) by unfold seg; ring]
  ring

/-- The endpoint bound on the fourth derivative ratio at displacement fraction r. -/
def endpoint (p : ℕ) (K S r : ℝ) := ratio4 p K ((1-r)*S+r) * exp (r/2)

private lemma endpoint_le {S r t : ℝ} (hS : S ∈ Set.Icc (1:ℝ) 2) (hu : S ∈ I₀)
    (hv : v ∈ I₀) (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc 0 r) :
    r4 (seg S v t)*F₀ (seg S v t) ≤ endpoint p K S r * F₀ S := by
  have hs := seg_mem hu hv ⟨ht.1,ht.2.trans hr.2⟩
  have hq : 1 ≤ (1-r)*S+r := by
    linarith only [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hS.1)]
  have hl : (1-r)*S+r ≤ seg S v t := by
    unfold seg
    linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hS.1),
      mul_nonneg ht.1 (sub_nonneg.mpr hv.1)]
  have hb : S-seg S v t ≤ r := by
    unfold seg
    linarith only [ht.2,mul_le_mul_of_nonneg_left (by linarith [hS.2,hv.1] : S-v ≤ 1) ht.1]
  have hf : F₀ (seg S v t) ≤ exp (r/2) * F₀ S := by
    rcases le_total (seg S v t) S with hle|hle
    · exact (F_ratio h hs hu hle).trans (mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (div_le_div_of_nonneg_right hb (by norm_num))) (F_positive h hu).le)
    exact (F_anti h hu hs hle).trans (le_mul_of_one_le_left (F_positive h hu).le
      (one_le_exp_iff.mpr (div_nonneg hr.1 (by norm_num))))
  unfold endpoint
  rw [mul_assoc]
  exact mul_le_mul (ratio4_anti h (zero_lt_one.trans_le hq) hl) hf (F_positive h hs).le
    (ratio4_pos h (zero_lt_one.trans_le hq)).le

omit h in
private lemma fall {u : ℝ → ℝ} {l r : ℝ} (hl : l ≤ r)
    (hd : ∀ t ∈ Icc l r, ∃ b, HasDerivAt u b t ∧ b ≤ 0) : u r ≤ u l := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc l r) _ _ _
    (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl) hl
  · intro t ht
    obtain ⟨_,hd',_⟩ := hd t ht
    exact hd'.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨_,hd',_⟩ := hd t (interior_subset ht)
    exact hd'.differentiableAt.differentiableWithinAt
  intro t ht
  obtain ⟨_,hd',hs⟩ := hd t (interior_subset ht)
  rwa [hd'.deriv]

private lemma piece {S l r : ℝ} (hS : S ∈ Icc (1:ℝ) 2) (hu : S ∈ I₀)
    (hv : v ∈ I₀) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    jet p K v (seg S v r) - jet p K v (seg S v l) ≤
      F₀ S*(v-S)^4*(endpoint p K S r * ((1-l)^4-(1-r)^4)/24) := by
  let B := endpoint p K S r * F₀ S
  let q := fun t => jet p K v (seg S v t) + (1-t)^4/24*((v-S)^4*B)
  have hle : q r ≤ q l := by
    apply fall hlr
    intro t ht
    have hlt := hl.trans ht.1
    have hrt := ht.2.trans hr
    have hs := seg_mem hu hv ⟨hlt,hrt⟩
    have he := endpoint_le h hS hu hv ⟨hl.trans hlr,hr⟩ ⟨hlt,ht.2⟩
    have hf := path_deriv h (zero_lt_one.trans_le hs.1 : 0 < seg S v t)
    refine ⟨_,hf.fun_add (((((hasDerivAt_id' t).const_sub 1).pow 4).div_const 24).mul_const _),?_⟩
    have hp := mul_nonneg (pow_nonneg (sub_nonneg.mpr hrt) 3) (show 0 ≤ (v-S)^4 by positivity)
    unfold B
    norm_num
    linarith only [mul_le_mul_of_nonneg_left he hp]
  unfold q B at hle
  linarith only [hle]

def remainder (p : ℕ) (K S : ℝ) := ∑ i ∈ Finset.range 12,
  endpoint p K S (((i:ℝ)+1)/12) * ((1-(i:ℝ)/12)^4-(1-((i:ℝ)+1)/12)^4)/24

private lemma window {S : ℝ} (hS : S ∈ Icc (1:ℝ) 2) : S ∈ I₀ := by
  have := h.dim
  push_cast at this
  exact ⟨hS.1,hS.2.trans (by linarith)⟩

private lemma jet_remainder {S : ℝ} (hS : S ∈ Icc (1:ℝ) 2) (hv : v ∈ I₀) :
    F₀ v - jet p K v S ≤ F₀ S*(v-S)^4*remainder p K S := by
  let j := fun i : ℕ => jet p K v (seg S v ((i:ℝ)/12))
  have he : F₀ v - jet p K v S = ∑ i ∈ Finset.range 12, (j (i+1) - j i) := by
    rw [Finset.sum_range_sub]
    norm_num [j,seg,jet]
  rw [he,remainder,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi₁ : (i:ℝ)+1 ≤ 12 := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  unfold j
  push_cast
  exact piece h hS (window h hS) hv (by positivity) (by linarith) (by linarith)

/-- The second divided difference decreases to the right of S. -/
private lemma divided {S u : ℝ} (hS : S ∈ I₀) (hu : S < u) (huv : u ≤ v) (hv : v ∈ I₀) :
    (F₀ v - F₀ S - deriv F₀ S*(v-S))/(v-S)^2 ≤
    (F₀ u - F₀ S - deriv F₀ S*(u-S))/(u-S)^2 := by
  let j := fun t => (t-S)*(r2 t*F₀ t) - deriv F₀ t + deriv F₀ S
  let l := fun t => (t-S)*(deriv F₀ t + deriv F₀ S) - 2*(F₀ t-F₀ S)
  have hj (t : ℝ) (ht : t ∈ Icc S v) : j t ≤ 0 := by
    have he : j t ≤ j S := by
      apply fall ht.1
      intro x hx
      have hx' : x ∈ I₀ := ⟨hS.1.trans hx.1,hx.2.trans (ht.2.trans hv.2)⟩
      have hx₀ := zero_lt_one.trans_le hx'.1
      refine ⟨(x-S)*(-r3 x*F₀ x),?_,mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr hx.1) (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (ratio3_pos h hx₀).le) (F_positive h hx').le)⟩
      refine (((((hasDerivAt_id' x).sub_const S).fun_mul (third h hx₀)).fun_sub
        (second h hx₀)).add_const (deriv F₀ S)).congr_deriv ?_
      ring
    simpa only [j,sub_self,zero_mul,zero_sub,neg_add_cancel] using he
  have hl (t : ℝ) (ht : t ∈ Icc S v) : l t ≤ 0 := by
    have he : l t ≤ l S := by
      apply fall ht.1
      intro x hx
      have hx' : x ∈ Icc S v := ⟨hx.1,hx.2.trans ht.2⟩
      have hx₀ := zero_lt_one.trans_le (hS.1.trans hx.1)
      refine ⟨j x,?_,hj x hx'⟩
      refine ((((hasDerivAt_id' x).sub_const S).fun_mul
        ((second h hx₀).add_const (deriv F₀ S))).fun_sub
        ((((F_deriv h hx₀).differentiableAt.hasDerivAt).sub_const (F₀ S)).const_mul 2)).congr_deriv ?_
      unfold j
      ring
    simpa only [l,sub_self,zero_mul,mul_zero,sub_zero] using he
  apply fall (u := fun t => (F₀ t - F₀ S - deriv F₀ S*(t-S))/(t-S)^2) huv
  intro t ht
  have hlt := hu.trans_le ht.1
  have hx := zero_lt_one.trans_le (hS.1.trans hlt.le)
  have hd := (hasDerivAt_id' t).sub_const S
  have hp := sub_pos.mpr hlt
  refine ⟨l t/(t-S)^3,?_,div_nonpos_of_nonpos_of_nonneg
    (hl t ⟨hlt.le,ht.2⟩) (by positivity)⟩
  refine (((((F_deriv h hx).differentiableAt.hasDerivAt).sub_const (F₀ S)).fun_sub
    (hd.const_mul (deriv F₀ S))).fun_div (hd.pow 2) (by simp only [Pi.pow_apply]; positivity)).congr_deriv ?_
  unfold l
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- Quadratic and cubic Taylor coefficients, in the normalization of B. -/
def Jstar (p : ℕ) (K S : ℝ) := ratio2 p K S / 2
def Astar (p : ℕ) (K S : ℝ) := ratio3 p K S / (6*Jstar p K S)

/-- For negative displacements the polynomial itself is used. To the
right it is held constant beyond the minimizing displacement. -/
def weightedSquare (S A B v : ℝ) :=
  let y := min (v-S) (A/(2*B))
  (v-S)^2*(1-A*y+B*y^2)

omit h in
lemma weightedSquare_cont (S A B : ℝ) : Continuous (weightedSquare S A B) := by
  unfold weightedSquare
  fun_prop

local notation "j₀" => Jstar p K
local notation "a₀" => Astar p K

lemma Jstar_pos (hv : 0 < v) : 0 < j₀ v := half_pos (ratio2_pos h hv)
lemma Astar_pos (hv : 0 < v) : 0 < a₀ v :=
  div_pos (ratio3_pos h hv) (mul_pos (by norm_num) (Jstar_pos h hv))

private lemma raw_bound {S B : ℝ} (hS : S ∈ Icc (1:ℝ) 2) (hv : v ∈ I₀)
    (hb : remainder p K S ≤ j₀ S*B) :
    F₀ v - F₀ S - deriv F₀ S*(v-S) ≤
      F₀ S*j₀ S*((v-S)^2*(1-a₀ S*(v-S)+B*(v-S)^2)) := by
  have hj := Jstar_pos h (zero_lt_one.trans_le hS.1)
  have ht := jet_remainder h hS hv
  have hr := mul_le_mul_of_nonneg_left hb (mul_nonneg (F_positive h (window h hS)).le
    (show 0 ≤ (v-S)^4 by positivity))
  have he : j₀ S*a₀ S = r3 S/6 := by unfold Astar; field_simp
  have hc := congrArg (fun x => F₀ S*(v-S)^3*x) he
  unfold jet at ht
  change _ * (v-S)^3 * _ = _ at hc
  unfold Jstar at hr hc ⊢
  linarith only [ht,hr,hc]

theorem upperB {S B : ℝ} (hS : S ∈ Icc (1:ℝ) 2) (hv : v ∈ I₀)
    (hb : 0 < B) (hr : remainder p K S ≤ j₀ S*B) :
    F₀ v ≤ F₀ S*(1-g₀ S*(v-S)+j₀ S*weightedSquare S (a₀ S) B v) := by
  have hs₀ := zero_lt_one.trans_le hS.1
  let t := a₀ S/(2*B)
  have hp : 0 < t := div_pos (Astar_pos h hs₀) (by positivity)
  have hgoal : F₀ v - F₀ S - deriv F₀ S*(v-S) ≤
      F₀ S*j₀ S*weightedSquare S (a₀ S) B v := by
    unfold weightedSquare
    dsimp only
    rcases le_total (v-S) t with hu|hu
    · rw [min_eq_left hu]
      exact raw_bound h hS hv hr
    rw [min_eq_right hu]
    have ht : S < S+t := by linarith
    have hle : S+t ≤ v := by linarith
    have hi : S+t ∈ I₀ := ⟨hS.1.trans ht.le,hle.trans hv.2⟩
    have hd := divided h (window h hS) ht hle hv
    have hh := (hd.trans (div_le_div_of_nonneg_right (raw_bound h hS hi hr) (sq_nonneg _)))
    rw [add_sub_cancel_left] at hh
    rw [show F₀ S*j₀ S*(t^2*(1-a₀ S*t+B*t^2))/t^2 =
      F₀ S*j₀ S*(1-a₀ S*t+B*t^2) by field_simp] at hh
    rw [div_le_iff₀ (sq_pos_of_pos (hp.trans_le hu))] at hh
    unfold t at hh
    linarith only [hh]
  rw [(F_deriv h hs₀).deriv] at hgoal
  linarith only [hgoal]

/-- Final B entry point: all analytic developments are internal. Only
the polynomial scores and scalar numerical comparisons are supplied. -/
theorem testB_of_scores (hk : 0 < k) (hk' : k ≤ K) {S B C b δ Q : ℝ}
    (square : Certificate p K (sq S) B)
    (weighted : Certificate p K (weightedSquare S (a₀ S) Q) C)
    (hS : S ∈ Icc (1:ℝ) 2) (hQ : 0 < Q)
    (hr : remainder p K S ≤ j₀ S*Q)
    (budget : 0 ≤ C) (pos : 0 < b)
    (curvature : b ≤ exp (-(1/2)) * g₀ 2 ^ 2 / 2)
    (sign : 0 ≤ 1+δ)
    (check : 1+lossB (j₀ S*C) b ≤ (1+δ)*(1-sigma k*B)) : Test p K δ :=
  testB h hk hk' square weighted hS (weightedSquare_cont _ _ _).continuousOn
    (Jstar_pos h (zero_lt_one.trans_le hS.1)).le budget pos curvature
    (fun _ hv => upperB h hS hv hQ hr) sign check

end SphericalCovering.SignedRegularShape
