module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16

/-- Derivatives in `(T, δ)` at `(T, 0)`, where the original abscissa is
`x = U*T + δ`. Thus `dx` differentiates *before* diagonal substitution. -/
@[ext] structure Jet5 where
  val : ℝ
  dT : ℝ
  dTT : ℝ
  dx : ℝ
  dTx : ℝ

namespace Jet5
open Finset

def C (c : ℝ) : Jet5 := ⟨c,0,0,0,0⟩
def T (z : ℝ) : Jet5 := ⟨z,1,0,0,0⟩
def X (U z : ℝ) : Jet5 := ⟨U*z,U,0,1,0⟩
def δ : Jet5 := ⟨0,0,0,1,0⟩

instance : Zero Jet5 := ⟨C 0⟩
instance : One Jet5 := ⟨C 1⟩
instance : Neg Jet5 := ⟨fun p => ⟨-p.val,-p.dT,-p.dTT,-p.dx,-p.dTx⟩⟩
instance : Add Jet5 := ⟨fun p q => ⟨p.val+q.val,p.dT+q.dT,p.dTT+q.dTT,p.dx+q.dx,p.dTx+q.dTx⟩⟩
instance : Sub Jet5 := ⟨fun p q => ⟨p.val-q.val,p.dT-q.dT,p.dTT-q.dTT,p.dx-q.dx,p.dTx-q.dTx⟩⟩
instance : Mul Jet5 := ⟨fun p q =>
  ⟨p.val*q.val, p.dT*q.val+p.val*q.dT,
    p.dTT*q.val+2*p.dT*q.dT+p.val*q.dTT, p.dx*q.val+p.val*q.dx,
    p.dTx*q.val+p.dx*q.dT+p.dT*q.dx+p.val*q.dTx⟩⟩

variable (p q : Jet5) (a b : ℝ)

@[simp] lemma val_add : (p+q).val = p.val+q.val := rfl
@[simp] lemma dT_add : (p+q).dT = p.dT+q.dT := rfl
@[simp] lemma dTT_add : (p+q).dTT = p.dTT+q.dTT := rfl
@[simp] lemma dx_add : (p+q).dx = p.dx+q.dx := rfl
@[simp] lemma dTx_add : (p+q).dTx = p.dTx+q.dTx := rfl
@[simp] lemma val_sub : (p-q).val = p.val-q.val := rfl
@[simp] lemma dT_sub : (p-q).dT = p.dT-q.dT := rfl
@[simp] lemma dTT_sub : (p-q).dTT = p.dTT-q.dTT := rfl
@[simp] lemma dx_sub : (p-q).dx = p.dx-q.dx := rfl
@[simp] lemma dTx_sub : (p-q).dTx = p.dTx-q.dTx := rfl
@[simp] lemma val_mul : (p*q).val = p.val*q.val := rfl
@[simp] lemma dT_mul : (p*q).dT = p.dT*q.val+p.val*q.dT := rfl
@[simp] lemma dTT_mul : (p*q).dTT = p.dTT*q.val+2*p.dT*q.dT+p.val*q.dTT := rfl
@[simp] lemma dx_mul : (p*q).dx = p.dx*q.val+p.val*q.dx := rfl
@[simp] lemma dTx_mul : (p*q).dTx = p.dTx*q.val+p.dx*q.dT+p.dT*q.dx+p.val*q.dTx := rfl
@[simp] lemma val_neg : (-p).val = -p.val := rfl
@[simp] lemma dT_neg : (-p).dT = -p.dT := rfl
@[simp] lemma dTT_neg : (-p).dTT = -p.dTT := rfl
@[simp] lemma dx_neg : (-p).dx = -p.dx := rfl
@[simp] lemma dTx_neg : (-p).dTx = -p.dTx := rfl
@[simp] lemma val_zero : (0 : Jet5).val = 0 := rfl
@[simp] lemma dT_zero : (0 : Jet5).dT = 0 := rfl
@[simp] lemma dTT_zero : (0 : Jet5).dTT = 0 := rfl
@[simp] lemma dx_zero : (0 : Jet5).dx = 0 := rfl
@[simp] lemma dTx_zero : (0 : Jet5).dTx = 0 := rfl
@[simp] lemma val_one : (1 : Jet5).val = 1 := rfl
@[simp] lemma dT_one : (1 : Jet5).dT = 0 := rfl
@[simp] lemma dTT_one : (1 : Jet5).dTT = 0 := rfl
@[simp] lemma dx_one : (1 : Jet5).dx = 0 := rfl
@[simp] lemma dTx_one : (1 : Jet5).dTx = 0 := rfl

instance : CommRing Jet5 where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  add_comm _ _ := by ext <;> simp [add_comm]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc _ _ _ := by ext <;> simp only [val_mul,dT_mul,dTT_mul,dx_mul,dTx_mul] <;> ring
  mul_comm _ _ := by ext <;> simp only [val_mul,dT_mul,dTT_mul,dx_mul,dTx_mul] <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring

@[simp] lemma C_zero : C 0 = 0 := rfl
@[simp] lemma C_one : C 1 = 1 := rfl
lemma C_add : C (a+b) = C a+C b := by ext <;> simp [C]
lemma C_sub : C (a-b) = C a-C b := by ext <;> simp [C]
lemma C_mul : C (a*b) = C a*C b := by ext <;> simp [C]

/-- Weighted mass of the retained Taylor coefficients, not of all
partial derivatives: the TT component carries the factorial divisor. -/
def norm (p : Jet5) : ℝ :=
  |p.val| + 0.01*|p.dT| + 0.00005*|p.dTT| + 0.01*|p.dx| + 0.0001*|p.dTx|

lemma norm_nonneg : 0 ≤ p.norm := by unfold norm; positivity
@[simp] lemma norm_zero : (0 : Jet5).norm = 0 := by simp [norm]
@[simp] lemma norm_C : (C a).norm = |a| := by simp [norm,C]
@[simp] lemma norm_C_mul : (C a*p).norm = |a| * p.norm := by
  simp [norm,C,abs_mul]
  ring

lemma norm_add : (p+q).norm ≤ p.norm+q.norm := by
  simp only [norm,val_add,dT_add,dTT_add,dx_add,dTx_add]
  linarith only [abs_add_le p.val q.val,abs_add_le p.dT q.dT,abs_add_le p.dTT q.dTT,
    abs_add_le p.dx q.dx,abs_add_le p.dTx q.dTx]

lemma norm_sub : (p-q).norm ≤ p.norm+q.norm := by
  rw [sub_eq_add_neg]
  exact (norm_add p (-q)).trans_eq (by simp [norm])

private lemma add_le {x y m n : ℝ} (h : |x| ≤ m) (k : |y| ≤ n) : |x+y| ≤ m+n :=
  (abs_add_le _ _).trans (add_le_add h k)

lemma norm_mul : (p*q).norm ≤ p.norm*q.norm := by
  have hT := abs_add_le (p.dT*q.val) (p.val*q.dT)
  have hTT := add_le (abs_add_le (p.dTT*q.val) (2*p.dT*q.dT)) (le_refl |p.val*q.dTT|)
  have hx := abs_add_le (p.dx*q.val) (p.val*q.dx)
  have hTx := add_le (add_le (abs_add_le (p.dTx*q.val) (p.dx*q.dT))
    (le_refl |p.dT*q.dx|)) (le_refl |p.val*q.dTx|)
  simp only [norm,val_mul,dT_mul,dTT_mul,dx_mul,dTx_mul]
  refine (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ) ≤ 0.01)))
    (mul_le_mul_of_nonneg_left hTT (by norm_num : (0:ℝ) ≤ 0.00005)))
    (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 0.01)))
    (mul_le_mul_of_nonneg_left hTx (by norm_num : (0:ℝ) ≤ 0.0001))).trans ?_
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma norm_sum {ι : Type*} (l : Finset ι) (v : ι → Jet5) :
    (∑ i ∈ l, v i).norm ≤ ∑ i ∈ l, (v i).norm := by
  classical
  induction l using Finset.induction_on with
  | empty => simp
  | @insert i l hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (norm_add _ _).trans (add_le_add le_rfl ih)

def s (t U z : ℝ) := 1 - C t * X U z ^ 2
def aJet (r t U z : ℝ) := T z - C (r*t) * X U z
def wJet (r t z : ℝ) (q y : Jet5) := T z*q - C ((1-t)*r)*y

/-- Homogeneous rows on the differences between true and approximate
jets. The boundary polynomials cancel. `Y` starts at 1, `Q` at 2. -/
def yRow (r t U z : ℝ) (P Q Y : ℕ → Jet5) (k : ℕ) :=
  C (1+((k:ℝ)-1)*t) * (Y (k+1) + X U z * Q (k+1)) - C ((k:ℝ)*(r*t)) * P (k-1)

def qRow (r t U z : ℝ) (P Q : ℕ → Jet5) (k : ℕ) :=
  let A := aJet r t U z
  let S := s t U z
  C (1+(k:ℝ)*t) * (S * Q (k+2)) - C (1-t) * (A * P k) -
    C k * ((C t * A^2 + S * C ((r*t)^2)) * Q k)

structure Defects (degree : ℕ) (r t U z : ℝ) (P Q Y : ℕ → Jet5) : Prop where
  degree_le : degree ≤ 24
  seedP : (P 0).norm ≤ 1/10^18
  seedQ : (Q 1).norm ≤ 1/10^18
  exactP : ∀ k ≤ degree, P (k+1) = T z * Q (k+1) + C (r*t) * Y (k+1)
  rowY : ∀ k ≤ degree, (C (r*(1-t)) * yRow r t U z P Q Y k).norm ≤ 1/10^21
  rowQ : ∀ k < degree, (C ((r*(1-t))^2) * qRow r t U z P Q k).norm ≤ 1/10^21

/-- The `C`-field (here named `D`) has a zero diagonal multiplier but a
nonzero transverse derivative, hence the term with `δ`. -/
def FJ (r t z L : ℝ) (g G : Jet5) (k : ℕ) (H D : ℕ → ℝ) (P Q Y : ℕ → Jet5) :=
  C L * G - (∑ i ∈ range (k+1), C (H i) * wJet r t z (Q (i+1)) (Y (i+1))) -
    C r * δ * (∑ i ∈ range (k+1), C (D i) * Q (i+1)) - P 0 * g

def Bstar (r : ℝ) (k : ℕ) (D B : ℕ → ℝ) (P Y : ℕ → Jet5) :=
  C r * (∑ i ∈ range (k+1), C (D i) * Y (i+1)) - ∑ i ∈ range (k+1), C (B i) * P i

/-- The speed constraint `U ≤ r` is needed in addition to the rectangular
bounds to control the ratio of `a` and `s` at the right endpoint. -/
structure Domain (r t U z : ℝ) : Prop where
  r₀ : 1 ≤ r
  r₁ : r ≤ 2.45
  t₀ : 0 ≤ t
  t₁ : t ≤ 1/41
  U₀ : 0 ≤ U
  U₁ : U ≤ 2.1
  Ur : U ≤ r
  z₀ : 0 ≤ z
  z₁ : z ≤ 1

variable {r t U z : ℝ} {P Q Y : ℕ → Jet5}

private lemma prod_le {x y : Jet5} {u v : ℝ} (hx : x.norm ≤ u) (hy : y.norm ≤ v) :
    (x*y).norm ≤ u*v :=
  (norm_mul x y).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

/-- Lower bound for multiplication by `s` after charging its nonconstant
coefficients. This avoids constructing an inverse in the truncated ring. -/
def gain (t U z : ℝ) := (1 - t*(U*z)^2) - 0.00321

namespace Domain
variable (h : Domain r t U z)
include h

lemma rpos : 0 < r := lt_of_lt_of_le zero_lt_one h.r₀
lemma u₀ : 0 ≤ r*t := mul_nonneg h.rpos.le h.t₀
lemma u₁ : r*t ≤ 0.06 :=
  (mul_le_mul h.r₁ h.t₁ h.t₀ (by norm_num)).trans (by norm_num)

lemma x₀ : 0 ≤ U*z := mul_nonneg h.U₀ h.z₀
lemma x₁ : U*z ≤ 2.1 :=
  (mul_le_mul h.U₁ h.z₁ h.z₀ (by norm_num)).trans_eq (mul_one _)

lemma norm_T : (T z).norm ≤ 1.01 := by
  simp [T,norm,abs_of_nonneg h.z₀]
  linarith only [h.z₁]

lemma norm_X : (X U z).norm ≤ 2.131 := by
  simp [X,norm,abs_of_nonneg h.x₀,abs_of_nonneg h.U₀]
  linarith only [h.x₁,h.U₁]

lemma gain_lower : 0.88879 ≤ gain t U z := by
  have ht := mul_le_mul h.t₁ (pow_le_pow_left₀ h.x₀ h.x₁ 2) (sq_nonneg _) (by norm_num)
  unfold gain
  linarith only [ht]

lemma gain_pos : 0 < gain t U z := lt_of_lt_of_le (by norm_num) h.gain_lower

private lemma tail : (s t U z - C (1-t*(U*z)^2)).norm ≤ 0.00321 := by
  have hx : (X U z - C (U*z)).norm ≤ 0.031 := by
    simp [norm,X,C,abs_of_nonneg h.U₀]
    linarith only [h.U₁]
  have hy : (X U z + C (U*z)).norm ≤ 4.231 := by
    refine (norm_add _ _).trans ?_
    rw [norm_C,abs_of_nonneg h.x₀]
    linarith only [h.norm_X,h.x₁]
  have he : s t U z - C (1-t*(U*z)^2) =
      C t * ((X U z - C (U*z)) * (X U z + C (U*z))) * (-1) := by
    rw [s,C_sub,C_one,C_mul,sq (U*z),C_mul]
    ring
  rw [he,mul_neg_one,show ∀ p : Jet5, (-p).norm = p.norm by intro p; simp [norm],
    norm_C_mul,abs_of_nonneg h.t₀]
  exact (mul_le_mul h.t₁ (prod_le hx hy) (norm_nonneg _) (by norm_num)).trans (by norm_num)

lemma norm_s : (s t U z).norm ≤ 1.008 * gain t U z := by
  have hg := h.gain_lower
  have hp : 0 ≤ 1-t*(U*z)^2 := by unfold gain at hg; linarith
  have he := norm_add (s t U z - C (1-t*(U*z)^2)) (C (1-t*(U*z)^2))
  rw [sub_add_cancel,norm_C,abs_of_nonneg hp] at he
  unfold gain at hg ⊢
  linarith only [h.tail,hg,he]

lemma gain_mul (v : Jet5) : gain t U z * v.norm ≤ (s t U z * v).norm := by
  have hp : 0 ≤ 1-t*(U*z)^2 := by have := h.gain_lower; unfold gain at this; linarith
  have he := norm_sub (s t U z * v) ((s t U z - C (1-t*(U*z)^2)) * v)
  rw [sub_mul,sub_sub_cancel,norm_C_mul,abs_of_nonneg hp] at he
  have ht := prod_le h.tail (le_refl v.norm)
  rw [sub_mul] at ht
  unfold gain
  linarith only [he,ht]

lemma norm_a : (aJet r t U z).norm ≤ 1.011 ∧
    (aJet r t U z).norm ≤ 1.016 * gain t U z := by
  have hru := mul_le_mul h.u₁ h.U₁ h.U₀ (by norm_num)
  have hp : 0 ≤ 1-r*t*U := by linarith only [hru]
  have hl : 0 ≤ z-r*t*(U*z) := by
    convert mul_nonneg hp h.z₀ using 1
    ring
  have hu : z-r*t*(U*z) ≤ 1-t*(U*z)^2 := by
    have hr : U*z ≤ r := (mul_le_of_le_one_right h.U₀ h.z₁).trans h.Ur
    linarith only [h.z₁,mul_le_mul_of_nonneg_right hr (mul_nonneg h.t₀ h.x₀)]
  have he : (aJet r t U z).norm = z-r*t*(U*z)+0.01*(1-r*t*U)+0.01*(r*t) := by
    simp [norm,aJet,T,C,X,abs_of_nonneg hl,abs_of_nonneg hp,abs_of_nonneg h.u₀]
  have hg := h.gain_lower
  unfold gain at hg ⊢
  constructor
  · linarith only [he,h.z₁,h.u₁,mul_nonneg h.u₀ h.x₀,mul_nonneg h.u₀ h.U₀]
  linarith only [he,hu,hg,h.u₁,mul_nonneg h.u₀ h.U₀]

lemma d_lower : 0.975 ≤ r*(1-t) := by
  calc
    _ ≤ 1-t := by linarith only [h.t₁]
    _ ≤ _ := le_mul_of_one_le_left (by linarith only [h.t₁]) h.r₀

lemma clear_Q {v : Jet5} (hv : (C ((r*(1-t))^2) * v).norm ≤ 1/10^21) :
    v.norm ≤ gain t U z * (1.19/10^21) := by
  rw [norm_C_mul,abs_of_nonneg (sq_nonneg _)] at hv
  have hd := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.975) h.d_lower 2
  linarith only [hv,mul_le_mul_of_nonneg_right hd (norm_nonneg v),h.gain_lower]

lemma clear_Y {v : Jet5} (hv : (C (r*(1-t)) * v).norm ≤ 1/10^21) :
    v.norm ≤ 0.975 * (1.19/10^21) := by
  rw [norm_C_mul,abs_of_nonneg (by linarith only [h.d_lower] : 0 ≤ r*(1-t))] at hv
  linarith only [hv,mul_le_mul_of_nonneg_right h.d_lower (norm_nonneg v)]

end Domain

namespace Defects

variable {d : ℕ} (hd : Defects d r t U z P Q Y) (h : Domain r t U z)
include hd h

lemma y_bound {k : ℕ} (hk : k ≤ d) :
    (Y (k+1) + X U z * Q (k+1)).norm ≤ (k:ℝ)*(r*t)*(P (k-1)).norm + 1.19/10^21 := by
  have hv := h.clear_Y (hd.rowY k hk)
  let v := Y (k+1) + X U z * Q (k+1)
  let w := C ((k:ℝ)*(r*t)) * P (k-1)
  have hn := norm_add (yRow r t U z P Q Y k) w
  have he : yRow r t U z P Q Y k + w = C (1+((k:ℝ)-1)*t)*v := sub_add_cancel _ _
  have hw : w.norm = (k:ℝ)*(r*t)*(P (k-1)).norm := by
    unfold w
    rw [norm_C_mul,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) h.u₀)]
  have hf : 0.975 ≤ 1+((k:ℝ)-1)*t := by
    linarith only [h.t₁,mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) h.t₀]
  rw [he,norm_C_mul,abs_of_nonneg (by linarith : 0 ≤ 1+((k:ℝ)-1)*t),hw] at hn
  change v.norm ≤ _
  by_cases hk₀ : k = 0
  · rw [hk₀] at hv
    rw [hk₀,Nat.cast_zero,zero_mul,zero_mul] at hn ⊢
    linarith only [hn,hv,mul_le_mul_of_nonneg_right
      (show (0.975:ℝ) ≤ 1+(0-1)*t by linarith only [h.t₁]) (norm_nonneg v)]
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk₀
  have hf₁ : 1 ≤ 1+((k:ℝ)-1)*t := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hk₁) h.t₀)
  linarith only [hn,hv,mul_le_mul_of_nonneg_right hf₁ (norm_nonneg v)]

/-- The `k = 0` row does not use `Q 0`. -/
lemma q_bound {k : ℕ} {E : ℝ} (hk : k < d) (hp : (P k).norm ≤ E)
    (hq : 0 < k → (Q k).norm ≤ E) :
    (Q (k+2)).norm ≤ 1.11*E + 1.19/10^21 := by
  let A := aJet r t U z
  let S := s t U z
  let R := gain t U z
  let M := C t * A^2 + S * C ((r*t)^2)
  have hR : 0 < R := h.gain_pos
  have hE := (norm_nonneg _).trans hp
  have hk₀ : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hk₁ : (k:ℝ) ≤ 23 := by exact_mod_cast Nat.le_of_lt_succ (hk.trans_le hd.degree_le)
  have ht := h.t₀
  have ht' : 0 ≤ 1-t := by linarith only [h.t₁]
  have hf : 0 < 1+(k:ℝ)*t := by positivity
  have hM : M.norm ≤ R * (1.028*t + 0.00363) := by
    have ha : (C t * A^2).norm ≤ t*(1.011*(1.016*R)) := by
      rw [norm_C_mul,abs_of_nonneg ht,sq]
      exact mul_le_mul_of_nonneg_left (prod_le h.norm_a.1 h.norm_a.2) ht
    have hb : (C ((r*t)^2)).norm ≤ 0.0036 := by
      rw [norm_C,abs_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ h.u₀ h.u₁ 2).trans (by norm_num)
    refine (norm_add _ _).trans ((add_le_add ha (prod_le h.norm_s hb)).trans ?_)
    change t*(1.011*(1.016*R)) + 1.008*R*0.0036 ≤ _
    linarith only [mul_nonneg ht hR.le,hR]
  have hQ : (C k * Q k).norm ≤ (k:ℝ)*E := by
    rw [norm_C_mul,abs_of_nonneg hk₀]
    by_cases hk' : 0 < k
    · exact mul_le_mul_of_nonneg_left (hq hk') hk₀
    simp [Nat.eq_zero_of_not_pos hk']
  have hP : (C (1-t) * (A * P k)).norm ≤ 1.016*R*E := by
    rw [norm_C_mul,abs_of_nonneg ht']
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht)).trans
      (prod_le h.norm_a.2 hp)
  have he : C (1+(k:ℝ)*t) * (S * Q (k+2)) =
      qRow r t U z P Q k + M * (C k * Q k) + C (1-t) * (A * P k) := by
    unfold qRow M S A
    dsimp only
    ring
  have hh := (norm_add _ _).trans (add_le_add
    ((norm_add _ _).trans (add_le_add (h.clear_Q (hd.rowQ k hk)) (prod_le hM hQ))) hP)
  rw [← he,norm_C_mul,abs_of_pos hf] at hh
  have hu := (mul_le_mul_of_nonneg_left (h.gain_mul (Q (k+2))) hf.le).trans hh
  change (1+(k:ℝ)*t)*(R*(Q (k+2)).norm) ≤
    R*(1.19/10^21) + R*(1.028*t+0.00363)*((k:ℝ)*E) + 1.016*R*E at hu
  apply le_of_mul_le_mul_left _ (mul_pos hf hR)
  have hn := mul_nonneg hR.le hE
  have ht₀ := mul_nonneg hk₀ ht
  linarith only [hu,hn,mul_le_mul_of_nonneg_right hk₁ hn,mul_nonneg ht₀ hn,
    mul_nonneg ht₀ hR.le]

lemma p_bound {k : ℕ} (hk : k ≤ d) :
    (P (k+1)).norm ≤ 1.011*(Q (k+1)).norm +
      0.06*((k:ℝ)*(r*t)*(P (k-1)).norm + 1.19/10^21) := by
  have he : P (k+1) = aJet r t U z * Q (k+1) +
      C (r*t) * (Y (k+1) + X U z * Q (k+1)) := by
    rw [hd.exactP k hk,aJet]
    ring
  rw [he]
  have hu : (C (r*t)).norm ≤ 0.06 := by rw [norm_C,abs_of_nonneg h.u₀]; exact h.u₁
  exact (norm_add _ _).trans (add_le_add (prod_le h.norm_a.1 le_rfl) (prod_le hu (hd.y_bound h hk)))

lemma two_step {k : ℕ} {E : ℝ} (hk : k < d) (hp : (P k).norm ≤ E)
    (hq : 0 < k → (Q k).norm ≤ E) :
    (P (k+2)).norm ≤ 1.22*E + 3/10^21 ∧ (Q (k+2)).norm ≤ 1.22*E + 3/10^21 := by
  have hE := (norm_nonneg _).trans hp
  have hq' := hd.q_bound h hk hp hq
  have hk' : k+1 ≤ 24 := hk.trans_le hd.degree_le
  have hp' := hd.p_bound h (k := k+1) hk
  rw [Nat.add_sub_cancel] at hp'
  have hv := mul_le_mul (show ((k+1:ℕ):ℝ) ≤ 24 by exact_mod_cast hk') h.u₁ h.u₀
    (by norm_num)
  have hu := mul_le_mul hv hp (norm_nonneg _) (by norm_num)
  constructor <;> linarith only [hE,hq',hp',hu]

omit hd h in
private def budget (m : ℕ) := (1.03 * 1.22^(m/2) - 0.015) / (10^18 : ℝ)

omit hd h in
private lemma budget_step (m : ℕ) : 1.22 * budget m + 3/10^21 ≤ budget (m+2) := by
  unfold budget
  rw [show (m+2)/2 = m/2+1 by omega,pow_succ (1.22:ℝ) (m/2)]
  linarith

private lemma parity (m : ℕ) (hm : m ≤ d+1) :
    (P m).norm ≤ budget m ∧ (0 < m → (Q m).norm ≤ budget m) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    exact ⟨hd.seedP.trans (by norm_num [budget]),fun h₀ => False.elim (by omega)⟩
  | one =>
    have hp := hd.p_bound h (k := 0) (Nat.zero_le _)
    norm_num only [Nat.cast_zero,zero_mul,zero_add] at hp
    constructor
    · unfold budget
      norm_num
      linarith only [hp,hd.seedQ]
    exact fun _ => hd.seedQ.trans (by norm_num [budget])
  | more m ih _ =>
    obtain ⟨hp,hq⟩ := ih (by omega)
    have hh := hd.two_step h (by omega) hp hq
    exact ⟨hh.1.trans (budget_step m),fun _ => hh.2.trans (budget_step m)⟩

/-- Twelve two-step transitions suffice, including the odd seed `P 1`,
whose error is slightly larger than the error in `Q 1`. -/
theorem stable (m : ℕ) (hm : m ≤ d+1) :
    (P m).norm ≤ 12/10^18 ∧ (0 < m → (Q m).norm ≤ 12/10^18) := by
  have hb : budget m ≤ 12/10^18 := by
    have := hd.degree_le
    have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.22) (show m/2 ≤ 12 by omega)
    unfold budget
    linarith only [hu]
  have hh := hd.parity h m hm
  exact ⟨hh.1.trans hb,fun h₀ => (hh.2 h₀).trans hb⟩

lemma stable_Y (k : ℕ) (hk : k ≤ d) : (Y (k+1)).norm ≤ 48/10^18 := by
  have hq := (hd.stable h (k+1) (by omega)).2 (by omega)
  have hp := (hd.stable h (k-1) (by omega)).1
  have hv := mul_le_mul (show (k:ℝ) ≤ 24 by exact_mod_cast hk.trans hd.degree_le) h.u₁ h.u₀ (by norm_num)
  have hu := mul_le_mul hv hp (norm_nonneg _) (by norm_num)
  have hy := norm_sub (Y (k+1)+X U z*Q (k+1)) (X U z*Q (k+1))
  rw [add_sub_cancel_right] at hy
  linarith only [hy,hd.y_bound h hk,hu,prod_le h.norm_X hq]

lemma stable_W (k : ℕ) (hk : k ≤ d) :
    (wJet r t z (Q (k+1)) (Y (k+1))).norm ≤ 132/10^18 := by
  have hq := (hd.stable h (k+1) (by omega)).2 (by omega)
  have hr : (C ((1-t)*r)).norm ≤ 2.45 := by
    rw [norm_C,abs_of_nonneg (mul_nonneg (by linarith only [h.t₁]) h.rpos.le)]
    exact (mul_le_of_le_one_left h.rpos.le (sub_le_self _ h.t₀)).trans h.r₁
  exact (norm_sub _ _).trans ((add_le_add (prod_le h.norm_T hq)
    (prod_le hr (hd.stable_Y h k hk))).trans (by norm_num))

omit hd h in
private lemma weighted {k : ℕ} {A : ℕ → ℝ} {v : ℕ → Jet5} {b : ℝ}
    (ha : ∑ i ∈ range (k+1), |A i| ≤ 27) (hv : ∀ i ≤ k, (v i).norm ≤ b) :
    (∑ i ∈ range (k+1), C (A i)*v i).norm ≤ 27*b := by
  have hb := (norm_nonneg _).trans (hv 0 (Nat.zero_le _))
  refine (norm_sum _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hb)
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [norm_C_mul]
  exact mul_le_mul_of_nonneg_left (hv i (Nat.le_of_lt_succ (mem_range.mp hi))) (abs_nonneg _)

/-- Signed output error. Even charging each coefficient family separately
fits the budget, since the partial-only `C` term costs only `0.01*r`. -/
theorem output {k : ℕ} {L : ℝ} {G g : Jet5} {H D B : ℕ → ℝ} (hk : k ≤ d)
    (hlg : |L| + g.norm ≤ 400) (hG : G.norm ≤ 1/10^18)
    (hh : ∑ i ∈ range (k+1), |H i| ≤ 27)
    (hc : ∑ i ∈ range (k+1), |D i| ≤ 27)
    (hb : ∑ i ∈ range (k+1), |B i| ≤ 27) :
    (FJ r t z L g G k H D P Q Y).norm ≤ 4/10^15 ∧
    (Bstar r k D B P Y).norm ≤ 4/10^15 := by
  have hw := weighted (v := fun i => wJet r t z (Q (i+1)) (Y (i+1))) hh
    (fun i hi => hd.stable_W h i (hi.trans hk))
  have hq := weighted (v := fun i => Q (i+1)) hc
    (fun i hi => (hd.stable h (i+1) (by omega)).2 (by omega))
  have hy := weighted (v := fun i => Y (i+1)) hc
    (fun i hi => hd.stable_Y h i (hi.trans hk))
  have hp := weighted (v := P) hb (fun i hi => (hd.stable h i (by omega)).1)
  have hr : (C r).norm ≤ 2.45 := by rw [norm_C,abs_of_pos h.rpos]; exact h.r₁
  have hδ : δ.norm ≤ 0.01 := by norm_num [δ,norm]
  have hL := prod_le (norm_C L).le hG
  have hm := prod_le hd.seedP (le_refl g.norm)
  constructor
  · refine (norm_sub _ _).trans ((add_le_add
      ((norm_sub _ _).trans (add_le_add ((norm_sub _ _).trans (add_le_add hL hw))
        (prod_le (prod_le hr hδ) hq))) hm).trans ?_)
    linarith only [hlg]
  exact (norm_sub _ _).trans ((add_le_add (prod_le hr hy) hp).trans (by norm_num))

end Defects

theorem FJ_sub (r t z L : ℝ) (g G G' : Jet5) (k : ℕ) (H D : ℕ → ℝ)
    (P Q Y P' Q' Y' : ℕ → Jet5) :
    FJ r t z L g G k H D P Q Y - FJ r t z L g G' k H D P' Q' Y' =
      FJ r t z L g (G-G') k H D (P-P') (Q-Q') (Y-Y') := by
  have hw (i : ℕ) :
      wJet r t z ((Q-Q') i) ((Y-Y') i) = wJet r t z (Q i) (Y i) - wJet r t z (Q' i) (Y' i) := by
    simp only [Pi.sub_apply,wJet]
    ring
  unfold FJ
  simp only [hw]
  simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,sub_mul]
  ring

theorem Bstar_sub (r : ℝ) (k : ℕ) (D B : ℕ → ℝ) (P Y P' Y' : ℕ → Jet5) :
    Bstar r k D B P Y - Bstar r k D B P' Y' = Bstar r k D B (P-P') (Y-Y') := by
  simp only [Bstar,Pi.sub_apply,mul_sub,sum_sub_distrib]
  ring

lemma bounds {v : Jet5} {b : ℝ} (hv : v.norm ≤ b) :
    |v.val| ≤ b ∧ |v.dT| ≤ 100*b ∧ |v.dTT| ≤ 20000*b ∧
    |v.dx| ≤ 100*b ∧ |v.dTx| ≤ 10000*b := by
  unfold norm at hv
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [hv,abs_nonneg v.val,abs_nonneg v.dT,abs_nonneg v.dTT,abs_nonneg v.dx,
      abs_nonneg v.dTx]

@[simp] lemma norm_eq_zero {v : Jet5} : v.norm = 0 ↔ v = 0 := by
  refine ⟨fun hv => ?_,fun hv => hv ▸ norm_zero⟩
  have hh := bounds hv.le
  simp only [mul_zero,abs_nonpos_iff] at hh
  exact Jet5.ext hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2

/-- Arithmetic allowances in the order of the seven (C16) tests. -/
theorem components {f b : Jet5} (hfb : f.norm ≤ 4/10^15 ∧ b.norm ≤ 4/10^15) :
    |f.val| ≤ 4/10^15 ∧ |f.dT| ≤ 4/10^13 ∧ |f.dTT| ≤ 8/10^11 ∧
    |f.dx| ≤ 4/10^13 ∧ |f.dTx| ≤ 4/10^11 ∧
    |b.val| ≤ 4/10^15 ∧ |b.dT| ≤ 4/10^13 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := bounds hfb.1
  obtain ⟨h₆,h₇,_⟩ := bounds hfb.2
  exact ⟨h₁,h₂.trans (by norm_num),h₃.trans (by norm_num),h₄.trans (by norm_num),
    h₅.trans (by norm_num),h₆,h₇.trans (by norm_num)⟩

end Jet5
end SphericalCovering.AngularLoss.Exterior.C16
