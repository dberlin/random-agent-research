import Trials

/-! Explicit finite bound for every output width and set of prescribed bits. -/
namespace ModularFactorBounds
open Finset Real
noncomputable section

variable {n k m p w l d S H : ℕ} {ρ θ δ : ℝ}

private theorem dimension (hk : 3 ≤ k) (hn : 4*k ≤ n) :
    ∃ m : ℕ, Odd m ∧ 2*k*(m+1) ≤ n ∧ n ≤ 8*k*m := by
  let q := n/(4*k)
  have h0 : 0 < 4*k := by omega
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le h0).mpr (by simpa)
  have hle : q*(4*k) ≤ n := Nat.div_mul_le_self ..
  have hlt : n < (q+1)*(4*k) := (Nat.div_lt_iff_lt_mul h0).mp (Nat.lt_succ_self q)
  refine ⟨2*(q-1)+1,⟨q-1,rfl⟩,?_,?_⟩
  · rw [show 2*(q-1)+1+1 = 2*q by omega]; nlinarith only [hle]
  · have hh := Nat.mul_le_mul_right (4*k) (show q+1 ≤ 2*(2*(q-1)+1) by omega)
    nlinarith only [hh,hlt]

private theorem separation {T : ℕ} (hk : 3 ≤ k) (hn : 4*k ≤ n) (hm : m+1 ≤ n)
    (hbig : 128*n^2 ≤ 2^(k-1)) (hlarge : 1048576 * 2^H ≤ n) (hδ : 0 < δ)
    (hent : log ((n:ℝ)^4/δ) ≤ l * entropyGap θ)
    (hgood : δ*(promise n k).card ≤ 2 * 2^H * (T:ℝ)) :
    1024*((m+1:ℝ)*(2*2^n)*(2^k * exp (-(l*entropyGap θ)))) ≤ (2:ℝ)^(k-1) * T := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : (2:ℝ)^n ≤ 72*n*k*(promise n k).card := by
    exact_mod_cast promise_card hk (by omega) hbig
  have hT : δ*2^n ≤ 144*(n:ℝ)*k*2^H*T := by
    nlinarith only [mul_le_mul_of_nonneg_left hd hδ.le,
      mul_le_mul_of_nonneg_left hgood (by positivity : (0:ℝ) ≤ 72*n*k)]
  have ht : exp (-(l*entropyGap θ)) ≤ δ/(n:ℝ)^4 := by
    apply (exp_le_exp.mpr (neg_le_neg hent)).trans
    rw [exp_neg, exp_log (by positivity), inv_div]
  have hx : (2:ℝ)^k = 2*2^(k-1) := by
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos (show 0 < k by omega), pow_succ']
    rfl
  have hcoeff : 589824*((m:ℝ)+1)*k*(2:ℝ)^H ≤ (n:ℝ)^3 := by
    have hh : (589824:ℝ)*2^H ≤ n := by exact_mod_cast
      (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 589824 ≤ 1048576)) hlarge)
    calc
      _ = (589824:ℝ)*2^H * (m+1) * k := by ring
      _ ≤ (n:ℝ)*n*n := by
        exact mul_le_mul (mul_le_mul hh (by exact_mod_cast hm) (by positivity) (by positivity))
          (by exact_mod_cast (show k ≤ n by omega)) (by positivity) (by positivity)
      _ = _ := by ring
  rw [hx]
  calc
    _ ≤ 1024*((m+1:ℝ)*(2*2^n)*(2*2^(k-1) * (δ/(n:ℝ)^4))) := by gcongr
    _ ≤ _ := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hT (by positivity : (0:ℝ) ≤ 4096*(m+1)),
        mul_le_mul_of_nonneg_right hcoeff (by positivity : (0:ℝ) ≤ n*T)]

/-- Quantitative inequality before taking asymptotics. The recognition threshold
is in natural logarithms; H is a constant depending only on the gap θ−ρ. -/
theorem recovery_finite [Fact p.Prime] (hk : 3 ≤ k) (hn : 4*k ≤ n)
    (hbig : 128*n^2 ≤ 2^(k-1)) (hlarge : 1048576*2^H ≤ n)
    (hδ : 0 < δ) (hθ : 0 < θ) (hθ' : θ < 1/2) (hgap : ρ + 2/(2:ℝ)^H ≤ θ)
    (hl : 0 < l) (hw : l ≤ w) (hent : log ((n:ℝ)^4/δ) ≤ l*entropyGap θ)
    {z : Positions w k} {out : Bool × Fin w → Signal}
    (hc : Circuit p n S d out) (hs : Recovers n z ρ δ out) :
    √((n:ℝ)/k) ≤ 96 * p * l * (degreeBound p S d H : ℝ) := by
  obtain ⟨m,ho,hfit,hlo⟩ := dimension hk hn
  have hm : m+1 ≤ n := (Nat.le_mul_of_pos_left _ (show 0 < 2*k by omega)).trans hfit
  have hm' : m+1 ≤ 2^(k-1) := hm.trans ((show n ≤ 128*n^2 by nlinarith).trans hbig)
  obtain ⟨y,f,hf,hgood⟩ := polynomial_hits hc hs hl hw H hθ (by linarith) hgap
  have he := separation hk hn hm hbig hlarge hδ hent hgood
  let C := (2:ℕ)^(n-2*k*m)
  have hfit' : 2*k+2*k*m ≤ n := by nlinarith only [hfit]
  have hC : C*(2^(2*k))^m = 2^n := by
    unfold C; rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hbox : Fintype.card (Box m (2*k) C (2^k)) ≤ 2*2^n := by
    rw [← hC]; apply box_size _ (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    have h : (2:ℕ)^k = 2*2^(k-1) := by
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos (show 0 < k by omega), pow_succ']
      rfl
    omega
  have hd := projection_lower_bound hk (by omega) hC hbox hm' ho hθ hθ' y hf he
  have hdn : n ≤ (96*p*l*degreeBound p S d H)^2 * k := by
    have h' := hd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ (Nat.sub_le p 1))) _))
    exact hlo.trans (by nlinarith only [Nat.mul_le_mul_left (8*k) h'])
  rw [Real.sqrt_le_iff, div_le_iff₀ (by exact_mod_cast (show 0 < k by omega) : (0:ℝ) < k)]
  exact ⟨by positivity, by exact_mod_cast hdn⟩

#print axioms recovery_finite
end
end ModularFactorBounds
