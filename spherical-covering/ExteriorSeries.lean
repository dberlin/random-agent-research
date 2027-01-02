module

public import ExteriorCheb
public import ExteriorDefect

@[expose] public section

/-! After evaluating the two parameter coordinates, each signed polynomial
has one real coefficient per shifted Chebyshev mode. Only these collected
coefficients are majorized. The value and transverse partial are independent. -/
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Series
open Finset Set

local notation "I₀" => Icc (0:ℝ) 1

def eval (n : ℕ) (a : ℕ → ℝ) (z : ℝ) := ∑ k ∈ range n, a k * cheb01 k z

def Represents (n : ℕ) (A : ℕ → ℝ) (p : ℝ → ℝ) : Prop :=
  ∃ a : ℕ → ℝ, p = eval n a ∧ ∀ k < n, |a k| ≤ A k

def mass (n : ℕ) (A : ℕ → ℝ) := ∑ k ∈ range n, A k

def slope (n : ℕ) (A : ℕ → ℝ) := ∑ k ∈ range n, A k * (2*(k:ℝ)^2)

def curvature (n : ℕ) (A : ℕ → ℝ) :=
  ∑ k ∈ range n, A k * (4*(k:ℝ)^2*((k:ℝ)^2-1)/3)

def charge (n : ℕ) (A B : ℕ → ℝ) :=
  mass n A + 0.01*slope n A + 0.00005*curvature n A + 0.01*mass n B + 0.0001*slope n B

variable {n : ℕ} {a b A B : ℕ → ℝ} {p q : ℝ → ℝ} {z : ℝ}

/-- Preserve signs in the initial-value check instead of charging the
entire seed expansion by its absolute coefficient mass. -/
lemma eval_zero (n : ℕ) (a : ℕ → ℝ) :
    eval n a 0 = ∑ k ∈ range n, a k * (-1)^k := by
  apply sum_congr rfl
  intro k _
  have h := cheb_cos Real.pi k
  simpa [cheb01,Real.cos_nat_mul_pi] using congrArg (a k * ·) h

theorem deriv_eval (n : ℕ) (a : ℕ → ℝ) (z : ℝ) :
    HasDerivAt (eval n a) (∑ k ∈ range n, a k * deriv (cheb01 k) z) z := by
  unfold eval
  exact HasDerivAt.fun_sum fun k _ => (cheb01_deriv k z).const_mul _

theorem second_eval (n : ℕ) (a : ℕ → ℝ) (z : ℝ) :
    HasDerivAt (deriv (eval n a)) (∑ k ∈ range n, a k * deriv (deriv (cheb01 k)) z) z := by
  rw [show deriv (eval n a) = fun x => ∑ k ∈ range n, a k * deriv (cheb01 k) x from
    funext fun x => (deriv_eval n a x).deriv]
  exact HasDerivAt.fun_sum fun k _ => (cheb01_second k z).const_mul _

private lemma sum_bound {u v : ℕ → ℝ} (ha : ∀ k < n, |a k| ≤ A k)
    (hu : ∀ k, |u k| ≤ v k) :
    |∑ k ∈ range n, a k * u k| ≤ ∑ k ∈ range n, A k * v k := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [abs_mul]
  have h := ha k (mem_range.mp hk)
  exact mul_le_mul h (hu k) (abs_nonneg _) ((abs_nonneg _).trans h)

namespace Represents

lemma diff (hp : Represents n A p) (x : ℝ) : DifferentiableAt ℝ p x := by
  obtain ⟨a,rfl,_⟩ := hp
  exact (deriv_eval n a x).differentiableAt

lemma diff₂ (hp : Represents n A p) (x : ℝ) : DifferentiableAt ℝ (deriv p) x := by
  obtain ⟨a,rfl,_⟩ := hp
  exact (second_eval n a x).differentiableAt

lemma val (hp : Represents n A p) (hz : z ∈ I₀) : |p z| ≤ mass n A := by
  obtain ⟨a,rfl,ha⟩ := hp
  simpa only [eval,mass,mul_one] using sum_bound ha (fun k => cheb01_bound k hz)

lemma dT (hp : Represents n A p) (hz : z ∈ I₀) : |deriv p z| ≤ slope n A := by
  obtain ⟨a,rfl,ha⟩ := hp
  rw [(deriv_eval n a z).deriv]
  exact sum_bound ha (fun k => cheb01_deriv_bound k hz)

lemma dTT (hp : Represents n A p) (hz : z ∈ I₀) :
    |deriv (deriv p) z| ≤ curvature n A := by
  obtain ⟨a,rfl,ha⟩ := hp
  rw [(second_eval n a z).deriv]
  exact sum_bound ha (fun k => cheb01_second_bound k hz)

lemma jet (hp : Represents n A p) (hq : Represents n B q) (hz : z ∈ I₀) :
    let j := Seed.jet p q z
    |j.val| ≤ mass n A ∧ |j.dT| ≤ slope n A ∧ |j.dTT| ≤ curvature n A ∧
    |j.dx| ≤ mass n B ∧ |j.dTx| ≤ slope n B := by
  exact ⟨hp.val hz,hp.dT hz,hp.dTT hz,hq.val hz,hq.dT hz⟩

lemma norm (hp : Represents n A p) (hq : Represents n B q) (hz : z ∈ I₀) :
    (Seed.jet p q z).norm ≤ charge n A B := by
  simp only [Jet5.norm,Seed.jet,charge]
  linarith only [hp.val hz,hp.dT hz,hp.dTT hz,hq.val hz,hq.dT hz]

lemma one (hp : Represents n A p) : Slope.One p (mass n A) (slope n A) :=
  ⟨fun _ => hp.val,fun x _ => hp.diff x,fun _ => hp.dT⟩

lemma two (hp : Represents n A p) : Slope.Two p (mass n A) (slope n A) (curvature n A) :=
  ⟨hp.one,fun _ _ => Filter.Eventually.of_forall hp.diff,fun x _ => hp.diff₂ x,fun _ => hp.dTT⟩

end Represents

/-- An equivalent single finite sum, useful for charging a parameter plane
without dividing by the individual derivative weights. -/
lemma charge_sum (n : ℕ) (A B : ℕ → ℝ) :
    charge n A B = ∑ k ∈ range n,
      (A k * (1 + 0.01*(2*(k:ℝ)^2) + 0.00005*(4*(k:ℝ)^2*((k:ℝ)^2-1)/3)) +
       B k * (0.01 + 0.0001*(2*(k:ℝ)^2))) := by
  simp only [charge,mass,slope,curvature,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- `d = r*(1-t)` and `v = d*U`. Both equations are polynomial in these
inputs; the transverse one uses `q`, not `deriv p / U`. -/
def diagonal (d v t c b : ℝ) (p : ℝ → ℝ) (z : ℝ) :=
  (d^2-t*v^2*z^2)*deriv p z - c*v^2*z*p z + b*v*d

def transverse (d v t c b : ℝ) (p q : ℝ → ℝ) (z : ℝ) :=
  (d^2-t*v^2*z^2)*q z - c*v*d*z*p z + b*d^2

/-- Check the signed, cleared residual once. Its mode slopes also certify
the differentiated equation, without a second residual expansion. -/
def Small (d : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (M : ℕ → ℝ), Represents m M f ∧ mass m M ≤ d^2/10^22 ∧ slope m M ≤ d^2/10^22

variable {d v t U c e : ℝ}

/-- A parameter-independent threshold when `d = r*(1-t)` on the strips. -/
lemma Small.of_uniform {f : ℝ → ℝ} (hd : 0.975 ≤ d) (hf : Represents n A f)
    (h₀ : mass n A ≤ 0.95/10^22) (h₁ : slope n A ≤ 0.95/10^22) : Small d f := by
  have h : 0.95/10^22 ≤ d^2/10^22 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.975) hd 2]
  exact ⟨n,A,hf,h₀.trans h,h₁.trans h⟩

lemma diagonal_eq (hv : d*U = v) (t c e : ℝ) (p : ℝ → ℝ) :
    diagonal d v t c e p = fun z => d^2 * Seed.residual t U (c*U^2) (e*U) p (deriv p) z := by
  funext z
  rw [diagonal,← hv,Seed.residual,Seed.weight]
  ring

lemma transverse_eq (hv : d*U = v) (t c e : ℝ) (p q : ℝ → ℝ) :
    transverse d v t c e p q = fun z => d^2 * Seed.residual t U (c*U) e p q z := by
  funext z
  rw [transverse,← hv,Seed.residual,Seed.weight]
  ring

private lemma unscale {x : ℝ} (hd : d ≠ 0) (h : |d^2*x| ≤ d^2/10^22) :
    |x| ≤ 1/10^22 := by
  rw [abs_mul,abs_of_nonneg (sq_nonneg d)] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hd)
  simpa only [mul_one_div] using h

lemma Small.channel {a : ℝ} (hd : d ≠ 0)
    (hp : ∀ z, DifferentiableAt ℝ p z) (hq : ∀ z, DifferentiableAt ℝ q z)
    (hr : Small d (fun z => d^2 * Seed.residual t U a e p q z)) :
    Seed.Channel t U a e p q := by
  obtain ⟨_,_,hf,h₀,h₁⟩ := hr
  refine ⟨fun _ hz => unscale hd ((hf.val hz).trans h₀),fun z hz => unscale hd ?_⟩
  have h := (hf.dT hz).trans h₁
  rwa [((Seed.residual_deriv t U a e (hp z) (hq z)).const_mul (d^2)).deriv] at h

/-- Only the two finite signed residuals need coefficient bounds. The seed
approximants themselves need no size bound in this step. -/
theorem seed_defects (hd : d ≠ 0) (hv : d*U = v)
    (hp : p = eval n a) (hq : q = eval n b)
    (hdiag : Small d (diagonal d v t c e p))
    (htrans : Small d (transverse d v t c e p q)) :
    Seed.Defects t U c e p q := by
  rw [diagonal_eq hv] at hdiag
  rw [transverse_eq hv] at htrans
  subst p q
  have h₀ := fun z => (deriv_eval n a z).differentiableAt
  have h₁ := fun z => (second_eval n a z).differentiableAt
  have h₂ := fun z => (deriv_eval n b z).differentiableAt
  exact ⟨fun z _ => h₀ z,hdiag.channel hd h₀ h₁,htrans.channel hd h₀ h₂⟩

end SphericalCovering.AngularLoss.Exterior.C16.Series
