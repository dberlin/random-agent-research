module

public import ExteriorArithmetic

@[expose] public section

/-! # The reciprocal comparison for all dimensions at least 41

The stronger row estimate from the signed chamber bound allows uniform
constants in place of the affine envelopes needed down to dimension 22.
All exponentials are bounded via integer powers of `exp 1`. -/
noncomputable section
namespace SphericalCovering.ExteriorHigh.Weights.Arithmetic.Reciprocal
open Module Real LinkBounds ChartGaussian ChartGaussian.Dirichlet
open Weights.Polynomial (theta kappa)

variable {d : ℕ} {K u : ℝ}
local notation "L" => (K/(d+1:ℝ))
local notation "S" => s (d+1) K
local notation "X" => x d

private lemma exp_upper (v b : ℝ) (i j : ℕ) (hi : 0 < i) (hb : 0 < b)
    (hv : i*v = j) (h : (2.719:ℝ)^j ≤ b^i) : exp v ≤ b := by
  apply le_of_pow_le_pow_left₀ hi.ne' hb.le
  rw [← exp_nat_mul,hv,← mul_one (j:ℝ),exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) j).trans h

private lemma rpow_upper {t r z : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (hz : r*(t-1) ≤ z) :
    t^r ≤ exp z := by
  rw [Real.rpow_def_of_pos ht,Real.exp_le_exp,mul_comm]
  exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ht) hr).trans hz

private lemma ratio_poly {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/41) :
    0 < 1+5*x-12*x^2 ∧ 1+5*x-12*x^2 ≤ 2.2*0.48*(1+x)*(1+2*x) ∧
    0 ≤ 1-(1-4*x^2)*(1+x)/(1+5*x-12*x^2) ∧
    1-(1-4*x^2)*(1+x)/(1+5*x-12*x^2) ≤ 4/47 := by
  have ha : 0 < 1+5*x-12*x^2 := by linarith [mul_le_mul_of_nonneg_right hx' hx.le]
  refine ⟨ha,by linarith [sq_nonneg x],sub_nonneg.mpr ((div_le_one ha).mpr ?_),?_⟩
  · linarith only [mul_nonneg hx.le (sq_nonneg (1-x))]
  have ht : 4*x/(1+6*x) ≤ 4/47 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  apply le_trans _ ht
  rw [sub_le_comm,le_div_iff₀ ha]
  field_simp
  linarith only [mul_nonneg hx.le (mul_nonneg hx.le (show 0 ≤ 1-x-6*x^2 by
    linarith [mul_le_mul_of_nonneg_right hx' hx.le]))]

private lemma tilted (hd : 40 ≤ d) (hl : 0.48 ≤ L) (hk : 0 < K) :
    0.8 < g₀ d K := by
  have hd' : (40:ℝ) ≤ d := by exact_mod_cast hd
  have hx : 0 < X := by unfold x;positivity
  have hx' : X ≤ 1/41 := by unfold x;rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
  have hl' : 0 < L := by positivity
  obtain ⟨ha,hb,hc,he⟩ := ratio_poly hx hx'
  let W := (1-4*X^2)*(1+X)/(1+5*X-12*X^2)
  let t := 1+X*((1+5*X-12*X^2)/(L*(1+X)*(1+2*X)))
  have hw : 0 < W := by unfold W;linarith only [he]
  have hw' : 0 ≤ 1-W := hc
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have ht' : t ≤ 1+2.2*X := by
    unfold t
    apply add_le_add le_rfl
    rw [mul_comm 2.2]
    apply mul_le_mul_of_nonneg_left _ hx.le
    rw [div_le_iff₀ (by positivity)]
    linarith only [hb,mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (1+X)*(1+2*X))]
  have hv : ((d:ℝ)+2)/2*(t-1) ≤ 23/20 := by
    have hx₁ : ((d:ℝ)+1)*X = 1 := mul_div_cancel₀ _ (by positivity)
    linarith only [hx₁,hx',mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ (d:ℝ)+2)]
  have hp : t^(((d:ℝ)+2)/2) ≤ 3.2 := (rpow_upper (zero_lt_one.trans_le ht) (by positivity) hv).trans
    (exp_upper _ _ 20 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  rw [g₀_eq (by omega) hk]
  change 0.8 < 1/((1-W)*t^(((d:ℝ)+2)/2)+W*t)
  have ht₀ := zero_lt_one.trans_le ht
  rw [lt_div_iff₀ (by positivity)]
  change 1-W ≤ 4/47 at he
  linarith only [ht',hx',he,mul_le_mul_of_nonneg_left hp hw',mul_le_mul_of_nonneg_left ht hw']

private lemma volumePoly {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/41) :
    1 ≤ (1-x)^2*(1+x)*(1+3*x) := by
  have h₂ := mul_le_mul_of_nonneg_right hx' hx.le
  have h₃ := mul_le_mul_of_nonneg_right hx' (sq_nonneg x)
  have h₄ : 0 ≤ x^4 := by positivity
  linarith only [h₂,h₃,h₄,hx]

variable (hd : 40 ≤ d) (g : Range (d+1) K u) (hs : s (d+1) K ≤ 0.52)
include hd g hs

private lemma ratio : kappa (d+1) K ≤ 0.94*C d K := by
  have hd' : (40:ℝ) ≤ d := by exact_mod_cast hd
  have hn : 0 < (d+1:ℝ) := by positivity
  have hx : 0 < X := by unfold x;positivity
  have hx' : X ≤ 1/41 := by unfold x;rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
  have he : S = 1-L := by unfold s;push_cast;rfl
  have hl : 0.48 ≤ L := by linarith
  have hl' : 0 < L := by linarith
  have hS := g.spos
  have hD := d_pos g
  have ht : 0 < 1+X*S/(L*(1+X)) := by positivity
  have hb : ((d:ℝ)+1)/2*((1+X*S/(L*(1+X)))-1) ≤ 13/24 := by
    rw [add_sub_cancel_left,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h₀ : ((d:ℝ)+1)*X = 1 := mul_div_cancel₀ _ hn.ne'
    linarith only [congrArg (· * S) h₀,hs,hl,mul_pos hl' hx]
  have ht' : (1+X*S/(L*(1+X)))^(((d:ℝ)+1)/2) ≤ 1.73 :=
    (rpow_upper ht (by positivity) hb).trans
      (exp_upper _ _ 24 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hv : 1 ≤ D (d+1)^2*(1+X)*(1+3*X) := by
    rw [show D (d+1) = 1-X by unfold D x;push_cast;field_simp]
    exact volumePoly hx hx'
  rw [Vol.kappa_eq g,C_eq (by omega)]
  push_cast
  change D (d+1)/(4*L^2*(1+X)*(1+3*X))*(1+X*S/(L*(1+X)))^(((d:ℝ)+1)/2) ≤
    0.94*(D (d+1)^3/(2*S*L))
  refine le_trans (mul_le_mul_of_nonneg_left ht' (by positivity)) ?_
  generalize L = l at hl hl' ⊢
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hv hl'.le,hl,hs]

omit g in
private lemma link : 1.18 ≤ Small.c d K ∧ 1.02 ≤ Small.gain d K := by
  have hd' : (40:ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0:ℝ) < d := by linarith
  have he : S = 1-L := by unfold s;push_cast;rfl
  have hl : 0.48 ≤ L := by linarith
  have hk : 19 ≤ K := by rw [le_div_iff₀ (by positivity)] at hl;linarith
  have ha : 0.466 ≤ ExteriorHigh.a (d+1) K := by
    rw [ExteriorHigh.a,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,le_div_iff₀ hd₀]
    rw [le_div_iff₀ (by positivity)] at hl
    linarith
  have hc : 1.18 ≤ Small.c d K := by unfold Small.c;linarith only [ha,hs]
  have hw : 0.94 ≤ w d K := by
    have hη : eta d K = K/d := by
      rw [eta,ExteriorHigh.a,Nat.cast_add,Nat.cast_one,add_sub_cancel_right];ring
    have hk₀ : 0 < K := by linarith
    have hp : 0 ≤ 2/(d+1:ℝ)-1/d := by
      rw [sub_nonneg,div_le_div_iff₀ hd₀ (by positivity)];linarith
    rw [w,hη,le_div_iff₀ (by positivity)]
    have hb : 1/(K/d)*(2/(d+1:ℝ)-1/d) ≤ 1/19 := by
      field_simp
      linarith only [hk,mul_le_mul_of_nonneg_right hk hd₀.le]
    linarith only [hb]
  have hb : 8*(2/5)/(d-1:ℝ) ≤ 0.083 := by rw [div_le_iff₀ (by linarith)];linarith
  exact ⟨hc,by unfold Small.gain;linarith only [hb,mul_le_mul hc hw (by norm_num) (by linarith)]⟩

/-- The complete reciprocal strip. None of the comparisons depend on
the particular chamber, or on the upper excess bound. -/
theorem pass : Pass d K := by
  have hd' : (40:ℝ) ≤ d := by exact_mod_cast hd
  have hn : 0 < (d+1:ℝ) := by positivity
  have he : S = 1-L := by unfold s;push_cast;rfl
  have hl : 0.48 ≤ L := by linarith
  have hl' : 0 < L := by linarith
  have hk : 19 ≤ K := by rw [le_div_iff₀ hn] at hl;linarith
  have hk₀ : 0 < K := by linarith
  have hθ : 0.95 ≤ theta K := by rw [theta,le_div_iff₀ (by positivity)];linarith
  have hS := g.spos
  have hD := d_pos g
  have hD' : 0.97 ≤ D (d+1) := by
    rw [D,Nat.cast_add,Nat.cast_one,le_div_iff₀ hn];linarith
  have hD₁ : D (d+1) ≤ 1 := by rw [D,Nat.cast_add,Nat.cast_one,div_le_iff₀ hn];linarith
  have hc : 0 < C d K := by rw [C_eq (by omega)];positivity
  have hec : C d K*S = D (d+1)^3/(2*L) := by
    rw [C_eq (by omega)]
    generalize L = l
    field_simp
  have hc' : C d K*S ≤ D (d+1)/(2*L) := by
    rw [hec]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa using pow_le_pow_of_le_one hD.le hD₁ (show 1 ≤ 3 by norm_num)
  have ha : Band.slope d K = (2*S-1)/D (d+1) := by
    unfold Band.slope ExteriorHigh.a s D
    push_cast
    rw [add_sub_cancel_right]
    field_simp;ring
  have hr : rate d K ≤ 0.084*(C d K*S) := by
    rw [rate,ha,mul_left_comm 0.084]
    apply mul_le_mul_of_nonneg_left _ hc.le
    refine max_le (by positivity) ((div_le_iff₀ hD).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left hD' hS.le,hs]
  have ht : rate d K < 0.09 := by
    apply lt_of_le_of_lt (hr.trans (mul_le_mul_of_nonneg_left hc' (by norm_num)))
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [hD₁,hl]
  have hp := ratio hd g hs
  obtain ⟨ha,hb⟩ := link hd hs
  have hrow : 1.02*C d K ≤ row d K := by rw [row,mul_comm];exact mul_le_mul_of_nonneg_left hb hc.le
  refine ⟨?_,?_,?_,?_⟩
  · have hm := tilted hd hl hk₀
    exact hp.trans_lt (by
      linarith only [hc,mul_lt_mul_of_pos_left hm (mul_pos (by linarith : 0 < Small.c d K) hc),
        mul_le_mul_of_nonneg_right ha hc.le])
  · linarith only [hr,mul_le_mul_of_nonneg_left hp hS.le,mul_le_mul_of_nonneg_left hrow hS.le,
      mul_pos hc hS]
  · have hm : 0.95*(C d K*S) ≤ theta K*D (d+1)/(2*L) := by
      apply le_trans (mul_le_mul_of_nonneg_left hc' (by norm_num))
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hθ hD.le) (by positivity)
    push_cast
    linarith only [hm,hr,mul_le_mul_of_nonneg_left hp hS.le,mul_le_mul_of_nonneg_left hrow hS.le,
      mul_pos hc hS]
  push_cast
  apply ht.trans
  rw [lt_div_iff₀ (by positivity)]
  linarith only [he,hS,mul_le_mul hθ hD' (by norm_num) (by linarith)]

omit g hs in
theorem of_large (hk : 1 < K) (hn : K < (d+1:ℕ)) (h : 0.52 < s (d+1) K →
    s (d+1) K ≤ ExteriorHigh.upper (d+1) →
    ∀ z ∈ Set.Icc 0 (Localization.radius (d+1) K), ∃ b : Band, b.Extended d K ∧
      z ∈ Set.Icc b.lo b.hi) : Arithmetic.Inputs d K :=
  ⟨fun h₀ => pass hd (u := K) ⟨by omega,hk,le_rfl,hn⟩ h₀,h⟩

omit g in
theorem strict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {B : Basis (Fin (d+1)) ℝ E} {r : ℝ}
    (hsig : SignedCondition B r) (hk : K = capParameter (d+1) r) (hk₁ : 1 < K)
    (hb : ∀ i, ‖B i‖ = 1) (hne : ¬RegularChamber B K) :
    regularPrice (d+1) K < price (basisForm B) := by
  obtain ⟨hl,hu⟩ := parameter_bounds B (by omega) hb hsig
  have h := of_large hd hk₁ ((hk.trans_le hl).trans_lt hu) (fun h => False.elim (h.not_ge hs))
  have he := (upper_iff (n := d+1) (K := K) (by omega)).mp (hs.trans (by
    unfold ExteriorHigh.upper
    split_ifs <;> norm_num))
  exact h.strict (by omega) he hsig hk hk₁ hb hne

end SphericalCovering.ExteriorHigh.Weights.Arithmetic.Reciprocal
