module

public import SignedLargeAssembly
public import SignedProductGridLargeCore
public import SignedRegularTransfer
public import SignedCertificate

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedLargePrice
open Real SignedProductMoments SignedRegularMoments SignedGate

/-! The dimension-400 endpoints bound the whole semi-infinite band.
The two strict inequalities leave room for the polynomial majorants of
the tilted moments. -/

def T (k : ℝ) := (k-1)/(k+1)
def base (p : ℕ) (K m : ℝ) :=
  (1/√(1+τ K m*(S p K m-1))-2.25/p)/√(1-τ K m/2)
def cubic (u : ℝ) :=
  ((√(u*(3*u^2+6500/399))/2)^((1:ℝ)/3)+2*(16:ℝ)^((1:ℝ)/3)/√399)^3/√399

variable {p : ℕ} {K m k u j x a W U : ℝ}
local notation "P" => (p:ℝ)
local notation "v" => S p K m
local notation "t" => τ K m
local notation "F₀" => field p K m
local notation "s" => (1/P)
local notation "Z" => base p K m

section Bounds
variable (g : Law p K m) (hp : 399 ≤ p) (hk : 6 ≤ k) (hl : k ≤ K)

include g in
lemma w_lower : K-1 ≤ w p K := by
  have hd : AngularLoss.regularD (p+1:ℕ) K ≤ 1 := by
    unfold AngularLoss.regularD
    rw [div_le_one (by linarith [g.dim])]
    linarith [g.lower]
  exact (le_div_iff₀ g.hd).mpr (mul_le_of_le_one_right g.kp.le hd)

include g in
lemma tau_le : t ≤ 1 := by
  rw [g.tau_eq]
  have hs : 0 < v := g.M_pos 2
  exact (div_le_one (add_pos g.w_pos hs)).mpr (by linarith)

include g hk hl in
lemma tau_lower : T k ≤ t := by
  have hw := w_lower g
  have hh : 0 < v := g.M_pos 2
  rw [T,g.tau_eq,div_le_div_iff₀ (by linarith) (add_pos g.w_pos hh)]
  linarith only [hw,hl,mul_le_mul_of_nonneg_left g.S_bounds.2 (by linarith : 0 ≤ k-1)]

include g hk hl hp in
lemma base_lower (hx' : x^2*((1+T k)*(1-T k/2)) ≤ 1) :
    x-0.0081 ≤ Z := by
  have hn : 399 ≤ P := by exact_mod_cast hp
  have hn' := g.hp
  have ht := g.tau_pos
  have hu := tau_le g
  have hT : 1/2 ≤ T k := by rw [T,le_div_iff₀ (by linarith)]; linarith
  have hlo := tau_lower g hk hl
  have hd : 0.5 ≤ 1-t/2 := by linarith
  have hd' : 0 < 1-t/2 := by linarith
  have h₁ : 0 < 1+t*(v-1) := by have := sub_nonneg.mpr g.S_bounds.1; positivity
  have h₂ : (1+t)*(1-t/2) ≤ (1+T k)*(1-T k/2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ t+T k-1 by linarith)]
  have ha : x ≤ 1/√(1+t*(v-1))/√(1-t/2) := by
    rw [div_div]
    have hz := (mul_le_mul_of_nonneg_right (show 1+t*(v-1) ≤ 1+t by
      linarith only [mul_le_mul_of_nonneg_left g.S_bounds.2 ht.le]) hd'.le).trans h₂
    rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,mul_pow,sq_sqrt h₁.le,sq_sqrt hd'.le,one_pow]
    exact (mul_le_mul_of_nonneg_left hz (sq_nonneg x)).trans hx'
  have hb : 2.25/P/√(1-t/2) ≤ 0.0081 := by
    have hs : 0.7 ≤ √(1-t/2) := le_sqrt_of_sq_le (by linarith)
    calc
      2.25/P/√(1-t/2) ≤ (2.25:ℝ)/399/0.7 := by gcongr
      _ ≤ 0.0081 := by norm_num
  rw [base,sub_div]
  exact sub_le_sub ha hb

include g hp in
private lemma exp_lower {b : ℝ} (hb : 0 < b) (hZ : b ≤ Z) (q : ℝ) (hq : q ≤ 399) :
    (P-q)*b ≤ P*Z*exp (-q/P) := by
  have hn := g.hp
  have hz := hb.trans_le hZ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (-q/P)) (mul_pos hn hz).le)
  rw [show P*Z*(-q/P+1) = (P-q)*Z by field_simp; ring]
  have : 0 ≤ P-q := by linarith [show 399 ≤ P by exact_mod_cast hp]
  exact mul_le_mul_of_nonneg_left hZ this

include g hp in
lemma square (hu : 0 ≤ u) (hj' : j ≤ 9) (hx : 0.95 ≤ x)
    (hZ : x-0.0081 ≤ Z) (hW : 0 < W)
    (h₂ : F₀ 2 0 ≤ u) (hd : diff s v F₀ ≤ -j*F₀ 2 0)
    (hw : u*(1-j/399) < (399-12)*(x-0.0081)*(W/399)) :
    F₀ 2 0+s*diff s v F₀ < P*Z*exp (-12/P)*(W/399) := by
  have hn := g.hp
  have hN : 399 ≤ P := by exact_mod_cast hp
  have hjp : 0 ≤ 1-j/P := sub_nonneg.mpr ((div_le_one hn).mpr (by linarith))
  have hz : 0 < x-0.0081 := by linarith
  have hnorm := exp_lower g hp hz hZ 12 (by norm_num)
  have hbound : F₀ 2 0+s*diff s v F₀ ≤ u*(1-j/P) := by
    rw [show j/P = (1/P)*j by ring] at hjp ⊢
    linarith only [mul_le_mul_of_nonneg_left hd (one_div_pos.mpr hn).le,
      mul_le_mul_of_nonneg_right h₂ hjp]
  refine lt_of_le_of_lt hbound (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hnorm (by positivity)))
  have hq : 1-j/P ≤ (P-12)/(399-12)*(1-j/399) := by
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hN) (show (0:ℝ) ≤ 399*P-j*(P+399-12) by
      linarith only [hN,mul_le_mul_of_nonneg_right hj' (by linarith : 0 ≤ P+399-12)])]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hq hu) ?_
  have hpos : 0 < (P-12)/(399-12) := div_pos (by linarith) (by norm_num)
  linarith only [mul_lt_mul_of_pos_left hw hpos]

private lemma cube_root_bound {a b : ℝ} (hp : 0 ≤ a) (hb : 0 ≤ b) (ha : a ≤ b^3) :
    a^((1:ℝ)/3) ≤ b := by
  refine le_trans (Real.rpow_le_rpow hp ha (by norm_num : (0:ℝ) ≤ 1/3)) ?_
  exact le_of_eq (by simpa only [Nat.cast_ofNat,one_div] using
    Real.pow_rpow_inv_natCast hb (by decide : 3 ≠ 0))

lemma cubic_le (ha : 0 ≤ a) (ht : u*(3*u^2+6500/399) ≤ (2*a^3)^2) :
    cubic u ≤ (a+2*2.52/19.97)^3/19.97 := by
  have hs : 19.97 ≤ √399 := le_sqrt_of_sq_le (by norm_num)
  have he : (√(u*(3*u^2+6500/399))/2)^((1:ℝ)/3) ≤ a := by
    refine cube_root_bound (by positivity) ha ?_
    rw [div_le_iff₀ (by norm_num),mul_comm (a^3) 2]
    exact (sqrt_le_iff).mpr ⟨by positivity,ht⟩
  have hf : (16:ℝ)^((1:ℝ)/3) ≤ 2.52 := cube_root_bound (by norm_num) (by norm_num) (by norm_num)
  unfold cubic
  gcongr

include g hp in
lemma cube (ha : 0 ≤ a) (ht : u*(3*u^2+6500/399) ≤ (2*a^3)^2)
    (hx : 0.95 ≤ x) (hZ : x-0.0081 ≤ Z) (hU : 0 < U)
    (hc : (a+2*2.52/19.97)^3/19.97 < 0.8*U) :
    cubic u < P*Z*exp (-49/P)*(U/399) := by
  have hN : 399 ≤ P := by exact_mod_cast hp
  have hz : 0 < x-0.0081 := by linarith
  have hnorm := exp_lower g hp hz hZ 49 (by norm_num)
  have he : 0.8*399 ≤ P*Z*exp (-49/P) := by
    refine le_trans ?_ hnorm
    linarith only [mul_le_mul (by linarith : (350:ℝ) ≤ P-49)
      (show 0.95-0.0081 ≤ x-0.0081 by linarith) (by norm_num) (by linarith)]
  refine lt_of_le_of_lt (cubic_le ha ht) (lt_of_lt_of_le hc ?_)
  linarith only [mul_le_mul_of_nonneg_right he hU.le]

end Bounds

open SignedProductGridLarge

/-- Outward rational bounds: `x` for the denominator, `a` for the
cube root, `W,U` for 399 times the second and one-sided third moments. -/
structure Endpoints (i : Large) (x a W U : ℝ) : Prop where
  kmin : 6 ≤ i.k.val
  rebate_le : (rebate i.first:ℝ) ≤ 9
  xlo : 0.95 ≤ x
  root : x^2*((1+T i.k.val)*(1-T i.k.val/2)) ≤ 1
  alo : 0 ≤ a
  cubic : m₂ i*(3*(m₂ i)^2+6500/399) ≤ (2*a^3)^2
  positive : 0 < W
  positive' : 0 < U
  square : m₂ i*(1-(rebate i.first:ℝ)/399) < (399-12)*(x-0.0081)*(W/399)
  cube : (a+2*2.52/19.97)^3/19.97 < 0.8*U
  price : 1+lossA (W/399) (U/399) ≤ (1+i.δ.val)*(1-sigma i.k.val*(W/399))

private lemma delta (i : Large) : i.δ.val = (i.loss:ℝ)/1000000/400 := rfl

local macro "check_price" : tactic => `(tactic|
  (constructor <;> norm_num [m₂,SignedProductGridLarge.price,rebate,T,lossA,sigma,Large.k,
    delta,Bound.whole]))

set_option maxHeartbeats 1500000 in
lemma endpoints {i : Large} (hi : i ∈ Large.rows) : ∃ x a W U, Endpoints i x a W U := by
  simp only [Large.rows,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h|h|h|h|h|h|h|h|h|h <;> subst i
  · refine ⟨0.9525,1.558,2.19,0.372,?_⟩
    check_price
  · refine ⟨0.9561,1.584,2.301,0.388,?_⟩
    check_price
  · refine ⟨0.9594,1.629,2.498,0.417,?_⟩
    check_price
  · refine ⟨0.9647,1.664,2.646,0.441,?_⟩
    check_price
  · refine ⟨0.9689,1.705,2.827,0.47,?_⟩
    check_price
  · refine ⟨0.9737,1.757,3.058,0.508,?_⟩
    check_price
  · refine ⟨0.9791,1.822,3.323,0.559,?_⟩
    check_price
  · refine ⟨0.9852,1.888,3.615,0.614,?_⟩
    check_price
  · refine ⟨0.9907,1.95,3.877,0.669,?_⟩
    check_price
  · refine ⟨0.9951,2.003,4.123,0.719,?_⟩
    check_price

theorem regular {i : Large} (g : Law p K m) (hp : 399 ≤ p) (hi : i ∈ Large.rows)
    (hl : i.k.val ≤ K) (h₂ : F₀ 2 0 ≤ m₂ i) (h₃ : 0 ≤ F₀ 3 0) (h₄ : F₀ 4 0 ≤ 6500)
    (hd : diff s v F₀ ≤ -(rebate i.first:ℝ)*F₀ 2 0) :
    SignedLargeAssembly.Regular (p+1) K i := by
  obtain ⟨x,a,W,U,b⟩ := endpoints hi
  have hm := g.variance_pos.le.trans h₂
  have hn : 399 ≤ P := by exact_mod_cast hp
  have hw : 5 ≤ w p K := by linarith only [b.kmin,hl,w_lower g]
  have hz := base_lower g hp b.kmin hl b.root
  have hsq := square g hp hm b.rebate_le b.xlo hz b.positive h₂ hd b.square
  have hcube := cube g hp b.alo b.cubic b.xlo hz b.positive' b.cube
  exact ⟨v,W/399,U/399,
    Certificate.of_lt g.toRange (sq_cont v) (g.square_lt (by linarith) hw
      (div_nonneg b.positive.le (by norm_num)) hsq),
    Certificate.of_lt g.toRange (cube_cont v) (g.cube_lt hn hw h₂ h₃ h₄
      (div_nonneg b.positive'.le (by norm_num)) hcube),b.price⟩

end SphericalCovering.SignedLargePrice
