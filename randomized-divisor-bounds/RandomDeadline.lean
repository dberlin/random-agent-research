module
public import RandomBin

@[expose] public section
noncomputable section
namespace RandomizedDivisorBounds
open Real Finset GrowingBudget AdaptiveDivisorBounds

variable {m h k T W : ℕ} {S : ℝ} {C : Type} [Fintype C]

lemma room (hk : 8 ≤ k) (hs : 1 ≤ S) (hm : 0 < m)
    (hl : 1000*(order k:ℝ) ≤ log ((m:ℝ)/S)) :
    Valid m k (order k) ∧ 2^36 * S * (order k:ℝ)^3 ≤ m*(q k)^(4*k^2) := by
  have hpos : 0 < S := by linarith
  have hl' := hl.trans (log_le_log (by positivity) (div_le_self (by positivity) hs))
  have v := valid_order hk hl'
  refine ⟨v,?_⟩
  let u : ℝ := order k
  have hu : 256 ≤ u := by unfold u; exact_mod_cast (order_bounds hk).1
  have hm' : S * exp (1000*u) ≤ m := by
    rw [mul_comm,← le_div_iff₀ hpos,← log_le_log_iff (exp_pos _) (by positivity),log_exp]
    exact hl
  have e : exp (-u/64) ≤ unitRate k := by
    have hf := v.scale; unfold u; linarith [exp_pos (-(order k:ℝ)/64)]
  have he : 2^36*u^3 ≤ exp (1000*u) * exp (-u/64)^2 := by
    rw [← exp_nat_mul,← exp_add]; push_cast
    have h : (100*u)^6 ≤ exp (600*u) := by
      rw [show 600*u = (6:ℕ)*(100*u) by push_cast; ring,exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (100*u)]) _
    have hh : u^3 ≤ u^6 := pow_le_pow_right₀ (by linarith) (by decide)
    refine le_trans ?_ (exp_le_exp.mpr (show 600*u ≤ _ by linarith))
    nlinarith only [hh,h,show 0 ≤ u^3 by positivity]
  calc
    _ = S * (2^36*u^3) := by unfold u; ring
    _ ≤ S * (exp (1000*u) * exp (-u/64)^2) := mul_le_mul_of_nonneg_left he hpos.le
    _ ≤ m * (unitRate k)^2 := by
      rw [← mul_assoc]
      exact mul_le_mul hm' (pow_le_pow_left₀ (exp_pos _).le e 2) (sq_nonneg _) (by positivity)
    _ = _ := by unfold unitRate; rw [← pow_mul]; ring_nf

lemma width_budget (hk : 8 ≤ k) (hs : 1 ≤ S) (hw : 0 < W)
    (hwidth : (W:ℝ) ≤ (2:ℝ)^S) (hroom : 2^36 * S * (order k:ℝ)^3 ≤ m*(q k)^(4*k^2)) :
    (k:ℝ)^2 ≤ m*(q k)^(4*k^2) ∧
    log ((2^(2*repetitions k)*W:ℕ):ℝ) * (k:ℝ)^2 ≤ m*(q k)^(4*k^2)/2^32 := by
  obtain ⟨ho,hk',hr,_⟩ := order_bounds hk
  have h1 : (256:ℝ) ≤ order k := by exact_mod_cast ho
  have h2 : (k:ℝ) ≤ order k := by exact_mod_cast hk'
  have h3 : (repetitions k:ℝ) ≤ order k := by exact_mod_cast hr
  have hw' : log W ≤ S := by
    have h := log_le_log (by positivity) hwidth
    rw [log_rpow (by norm_num : (0:ℝ)<2)] at h
    exact h.trans (mul_le_of_le_one_right (by linarith) log_two_le)
  have h4 : log ((2^(2*repetitions k)*W:ℕ):ℝ) ≤ 3*S*order k := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity) (by positivity),log_pow]
    push_cast
    nlinarith only [hw',h3,h1,hs,mul_le_mul_of_nonneg_left log_two_le
      (Nat.cast_nonneg (α:=ℝ) (repetitions k)),mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hs)]
  have h5 : (k:ℝ)^2 ≤ (order k:ℝ)^2 := pow_le_pow_left₀ (by positivity) h2 _
  have h6 : 0 ≤ S := by linarith
  constructor
  · exact le_trans (by nlinarith only [h5,mul_le_mul_of_nonneg_right h1 (sq_nonneg (order k:ℝ)),
      mul_le_mul_of_nonneg_right hs (show 0 ≤ (order k:ℝ)^3 by positivity),sq_nonneg (order k:ℝ)]) hroom
  · nlinarith only [hroom,mul_le_mul h4 h5 (sq_nonneg _) (by positivity),
      show 0 ≤ S*(order k:ℝ)^3 by positivity]

lemma loss_tiny (v : Valid m k h) : small m k * (m:ℝ)^3 ≤ 1 := by
  have hl := v.large
  have hs : 3*2^16*log m ≤ s0 m k := by
    nlinarith only [hl,v.sizes.1,mul_le_mul_of_nonneg_right hl (show 0 ≤ log m by linarith)]
  have hp : (0:ℝ) < m := by exact_mod_cast v.pos
  unfold small
  rw [← log_le_log_iff (by positivity) zero_lt_one,log_mul (exp_pos _).ne' (by positivity),
    log_exp,log_pow,log_one]
  push_cast; linarith

/-- For the amplified error the right hand side is O(1/(mk)). -/
lemma sparse_acceptances (v : Valid m k (order k)) (ρ : ℝ) (hp : 0 ≤ ρ)
    (e : ℝ) (he : 0 ≤ e) (he' : e*(k:ℝ)^8 ≤ 1)
    (ht : (1-e) * ρ / 2 ≤ small m k + 2*k *
      (3*e/normFactor (2^(depth m (order k)-1)) + small m k)) :
    ρ*m*k ≤ 10^11 := by
  let G := normFactor (2^(depth m (order k)-1))
  have hg : 0 < G := zero_lt_one.trans_le (norm_one (by positivity))
  have hk : (8:ℝ) ≤ k := by exact_mod_cast v.hk
  have hk1 : (1:ℝ) ≤ k := by linarith
  have he1 : e ≤ 1/2 := by
    have h2 : (2:ℝ) ≤ (k:ℝ)^8 := by nlinarith [pow_le_pow_left₀ (by norm_num) hk 8]
    nlinarith only [mul_le_mul_of_nonneg_left h2 he,he']
  have hl : (order k:ℝ) ≤ 300000 * (k:ℝ)^3 := by
    have hlog : log k ≤ (k:ℝ) := by linarith [log_le_sub_one_of_pos (by linarith : 0 < (k:ℝ))]
    nlinarith only [(order_bounds v.hk).2.2.2,mul_le_mul_of_nonneg_left hlog (sq_nonneg (k:ℝ))]
  have hc : e * m * (k:ℝ)^2 / G ≤ 10^9 := by
    have hkm : (m:ℝ) ≤ 2048*(300000*(k:ℝ)^3)*G :=
      v.norm_size.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num)) hg.le)
    have he5 : e * (k:ℝ)^5 ≤ 1 := (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hk1 (by decide : 5 ≤ 8)) he).trans he'
    rw [div_le_iff₀ hg]
    nlinarith only [mul_le_mul_of_nonneg_left hkm (show 0 ≤ e*(k:ℝ)^2 by positivity),
      mul_le_mul_of_nonneg_right he5 hg.le,hg]
  have hm : (k:ℝ) ≤ m := (show (k:ℝ) ≤ order k by exact_mod_cast (order_bounds v.hk).2.1).trans
    (by linarith [v.hm_small.1,Nat.cast_nonneg (α:=ℝ) (order k)])
  have hs : small m k * m * (k:ℝ)^2 ≤ 1 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (show (m:ℝ)*k^2 ≤ (m:ℝ)^3 by
      rw [pow_succ' (m:ℝ) 2]; gcongr)
      (exp_pos _).le).trans (loss_tiny v)
  have hs' : small m k * m * k ≤ 1 := (mul_le_mul_of_nonneg_left
    (show (k:ℝ) ≤ (k:ℝ)^2 by nlinarith) (mul_nonneg (exp_pos _).le (Nat.cast_nonneg _))).trans hs
  change (1-e)*ρ/2 ≤ small m k + 2*k*(3*e/G + small m k) at ht
  simp only [div_eq_mul_inv] at hc ht
  linarith only [hc,hs,hs',mul_le_mul_of_nonneg_right ht (show 0 ≤ (m:ℝ)*k by positivity),
    mul_le_mul_of_nonneg_right he1 (show 0 ≤ ρ*m*k by positivity)]

/-- Finite form uniform in the program, seed law, and required acceptance set. -/
theorem finite_deadline (P : RandomBP m W C) {Y : Finset (Input m)}
    (hsep : P.Separates T Y (forbidden m) (1/3)) (hY : Disjoint Y (forbidden m))
    (hk : 8 ≤ k) (hs : 1 ≤ S) (hm : 0 < m) (hw : 0 < W) (hwidth : (W:ℝ) ≤ (2:ℝ)^S)
    (hl : 1000*(order k:ℝ) ≤ log ((m:ℝ)/S)) (hy : 10^11 < density Y*m*k) :
    (m:ℝ)*k ≤ 1000 * log k * T := by
  obtain ⟨v,hroom⟩ := room hk hs hm hl
  obtain ⟨h1,h2⟩ := width_budget hk hs hw hwidth hroom
  obtain ⟨Q,hQ⟩ := P.amplify hm hw hsep (repetitions k)
  have ht : k*m < 2*repetitions k*(T+1)+2*m := by
    by_contra! ht
    have he := v.tradeoff Q (by positivity) hQ hY ht h1 h2
    exact hy.not_ge (sparse_acceptances v _ (by unfold density; positivity) _ (by positivity)
      (amplification_decay hk) he)
  have ht' : (k:ℝ)*m < 2*repetitions k*((T:ℝ)+1)+2*m := by exact_mod_cast ht
  have hr : (repetitions k:ℝ) ≤ order k := by exact_mod_cast (order_bounds hk).2.2.1
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [ht',mul_le_mul_of_nonneg_right (repetition_bounds hk).2.2 (Nat.cast_nonneg (α:=ℝ) T),
    mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α:=ℝ) m),hr,v.hm_small.1,
    Nat.cast_nonneg (α:=ℝ) m]

#print axioms finite_deadline
end RandomizedDivisorBounds
