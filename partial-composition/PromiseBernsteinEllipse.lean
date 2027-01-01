module

public import PromiseSuffixType
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint.Bernstein
open Real Suffix
open scoped ComplexConjugate

private def ellipseSize (z : ℂ) := ‖z+1‖ + ‖z-1‖

private lemma doubling (z : ℂ) :
    ellipseSize (2*z^2-1) = ellipseSize z ^ 2 - 2 := by
  have h : ‖z+1‖^2 + ‖z-1‖^2 = 2*‖z‖^2 + 2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.sub_re,
      Complex.add_im,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  unfold ellipseSize
  rw [sub_add_cancel,show 2*z^2-1-1 = 2*(z+1)*(z-1) by ring,norm_mul,norm_pow,
    norm_mul,norm_mul,Complex.norm_ofNat]
  linarith only [h]

private lemma imaginary (z : ℂ) {t : ℝ} (tp : 0 ≤ t) (h : ellipseSize z ≤ 2*cosh t) :
    z.im ≤ sinh t := by
  have triangle : ‖(z+1)-conj (z-1)‖ ≤ 2*cosh t := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_conj]
    exact h
  have sq := pow_le_pow_left₀ (norm_nonneg _) triangle 2
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.add_re,
    Complex.conj_re,Complex.sub_im,Complex.add_im,Complex.conj_im,Complex.one_re,Complex.one_im] at sq
  nlinarith only [sq,cosh_sq t,sinh_nonneg_iff.mpr tp]

/-- Real-valued on the axis, bounded by one there, with a possibly huge
prefactor in the exponential-type estimate. -/
structure Band (L : ℝ) (F : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ F
  axis : ∀ x : ℝ, (F x).im = 0 ∧ |(F x).re| ≤ 1
  growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖F z‖ ≤ C*exp (L*|z.im|)

variable {L : ℝ} {F : ℂ → ℂ}

lemma Band.tight (a : Band L F) (z : ℂ) : ‖F z‖ ≤ exp (L*|z.im|) := by
  let X := fun w : ℂ => (z.re:ℂ) + (z.im:ℂ)*(w*Complex.I)
  let A := fun w => F (X w) * Complex.exp (-((L*|z.im|:ℝ):ℂ)*w)
  have dif : Differentiable ℂ F := a.entire
  have da : Differentiable ℂ A := by unfold A X; fun_prop
  have value (w : ℂ) : ‖A w‖ = ‖F (X w)‖ / exp (L*|z.im| * w.re) := by
    unfold A
    rw [norm_mul,Complex.norm_exp,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,
      Real.exp_neg,div_eq_mul_inv]
  obtain ⟨C,_,cap⟩ := a.growth
  have bd (w : ℂ) (hw : 0 ≤ w.re) : ‖A w‖ ≤ C := by
    rw [value,div_le_iff₀ (exp_pos _)]
    have eq : |(X w).im| = |z.im| * w.re := by
      simp only [X,Complex.add_im,Complex.ofReal_im,zero_add,Complex.im_ofReal_mul,
        Complex.mul_I_im,abs_mul,abs_of_nonneg hw]
    simpa only [eq,mul_assoc] using cap (X w)
  have edge (x : ℝ) : ‖A (x*Complex.I)‖ ≤ 1 := by
    let y := z.re-z.im*x
    have eq : X (x*Complex.I) = (y:ℂ) := by simp [X,y,mul_assoc,sub_eq_add_neg]
    have re : ((F y).re:ℂ) = F y := by simpa only [(a.axis y).1,Complex.ofReal_zero,
      zero_mul,add_zero] using Complex.re_add_im (F y)
    rw [value,Complex.mul_I_re,Complex.ofReal_im,neg_zero,mul_zero,exp_zero,div_one,eq]
    exact (congrArg norm re).symm.le.trans (by rw [Complex.norm_real,Real.norm_eq_abs]; exact (a.axis y).2)
  have base : X 1 = z := by simp only [X,one_mul,Complex.re_add_im]
  have b := bounded_right da bd edge (z:=1) (by simp)
  rwa [value,Complex.one_re,mul_one,div_le_iff₀ (exp_pos _),one_mul,base] at b

lemma Band.double (a : Band L F) (lp : 0 ≤ L) : Band (2*L) (fun w => 2*F w^2-1) := by
  have df := a.entire
  refine ⟨by fun_prop,?_,3,by norm_num,?_⟩
  · intro x
    obtain ⟨zero,cap⟩ := a.axis x
    have b := abs_le.mp cap
    have re : ((F x).re:ℂ) = F x := by
      simpa only [zero,Complex.ofReal_zero,zero_mul,add_zero] using Complex.re_add_im (F x)
    have val : 2*F x^2-1 = ((2*(F x).re^2-1:ℝ):ℂ) := by push_cast; rw [re]
    rw [val,Complex.ofReal_im,Complex.ofReal_re]
    refine ⟨rfl,abs_le.mpr ?_⟩
    constructor <;> nlinarith [b.1,b.2]
  intro z
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_ofNat,norm_pow,norm_one,mul_assoc (2:ℝ) L,
    two_mul (L*|z.im|),Real.exp_add]
  have t := pow_le_pow_left₀ (norm_nonneg _) (a.tight z) 2
  have h := one_le_exp (mul_nonneg lp (abs_nonneg z.im))
  nlinarith only [t,h]

private lemma gross (a : Band L F) (z : ℂ) :
    ellipseSize (F z) ≤ 3 * (2*cosh (L*|z.im|)) := by
  have plus := norm_add_le (F z) 1
  have minus := norm_sub_le (F z) 1
  rw [norm_one] at plus minus
  have e : exp (L*|z.im|) ≤ 2*cosh (L*|z.im|) := by
    rw [cosh_eq]; linarith only [exp_pos (-(L*|z.im|))]
  unfold ellipseSize
  linarith only [plus,minus,e,a.tight z,one_le_cosh (L*|z.im|)]

private lemma exceed (z : ℂ) {ε : ℝ} (ep : 0 < ε) (a : Band L F) (lp : 0 ≤ L)
    (big : (1+ε)*(2*cosh (L*|z.im|)) ≤ ellipseSize (F z)) (n : ℕ) :
    1+((n:ℝ)+1)*ε ≤ 3 := by
  induction n generalizing L F ε with
  | zero =>
    have p : 0 < 2*cosh (L*|z.im|) := mul_pos (by norm_num) (cosh_pos _)
    simpa only [Nat.cast_zero,zero_add,one_mul] using
      (mul_le_mul_iff_left₀ p).mp (big.trans (gross a z))
  | succ n ih =>
    let t := L*|z.im|
    have p : 0 < 2*cosh t := mul_pos (by norm_num) (cosh_pos _)
    have b := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1+ε) p.le) big 2
    have next : (1+2*ε)*(2*cosh (2*L*|z.im|)) ≤ ellipseSize (2*F z^2-1) := by
      rw [doubling,mul_assoc (2:ℝ) L]
      have dup : 2*cosh (2*t) = (2*cosh t)^2-2 := by
        rw [cosh_two_mul]; linarith only [cosh_sq t]
      rw [dup]
      nlinarith only [b,ep,sq_nonneg (ε*(2*cosh t))]
    have more := ih (by positivity : 0 < 2*ε) (a.double lp) (by positivity) next
    rw [Nat.cast_succ]
    nlinarith only [more,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) ep.le]

/-- Doubling via the quadratic Chebyshev polynomial removes the crude
constant in the ellipse bound without a boundary regularity assumption. -/
theorem Band.sinh_bound (a : Band L F) (lp : 0 ≤ L) (z : ℂ) :
    (F z).im ≤ sinh (L*|z.im|) := by
  apply imaginary _ (mul_nonneg lp (abs_nonneg _))
  by_contra! greater
  let b := 2*cosh (L*|z.im|)
  have bp : 0 < b := mul_pos (by norm_num) (cosh_pos _)
  let ε := ellipseSize (F z)/b-1
  have ep : 0 < ε := sub_pos.mpr ((one_lt_div bp).mpr greater)
  have big : (1+ε)*b ≤ ellipseSize (F z) := by
    unfold ε
    rw [add_comm,sub_add_cancel,div_mul_cancel₀ _ bp.ne']
  obtain ⟨n,hn⟩ := exists_nat_gt (3/ε)
  linarith only [exceed z ep a lp big n,(div_lt_iff₀ ep).mp hn,ep]

end PartialComposition.Endpoint.Bernstein
