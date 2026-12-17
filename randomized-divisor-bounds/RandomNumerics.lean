module
public import RandomScale
public import PrimeIndependence
public import PrimeCycles

@[expose] public section
noncomputable section
namespace RandomizedDivisorBounds
open Real Finset GrowingBudget AdaptiveDivisorBounds LeastPrimeBitBounds

lemma exp_two (i : ℕ) : (2:ℝ)^i = exp (i*log 2) := by
  rw [exp_nat_mul,exp_log (by norm_num)]

variable {m h k : ℕ} {A B : Finset (Fin m)}
namespace Valid
variable (v : Valid m k h)
include v

lemma hm_small : 1000 * (h:ℝ) ≤ m ∧ 1000 ≤ (m:ℝ) := by
  have hp : (0:ℝ) < m := by exact_mod_cast v.pos
  constructor <;> linarith [log_le_sub_one_of_pos hp,v.large,v.hlog]

lemma logsmall : 100000 * log m ≤ s0 m k := by
  have hl := v.large
  nlinarith only [v.sizes.1,hl,mul_le_mul_of_nonneg_right hl (show 0 ≤ log m by linarith)]

lemma sieve_factor (U : Finset ℕ) (hu : ∀ p ∈ U, Nat.Prime p ∧ p ≤ 2^m) :
    ((boardFee h:ℝ) + 2*(6*m)*(1+LeastPrimeBitBounds.harmonic U)) *
        densityFee U (4*h) (6*m) ^ 2 ≤ exp (s0 m k / 64) := by
  let l := log m
  have hl : 250000 ≤ l := v.large
  have hp : 0 < m := v.pos
  have hh : (256:ℝ) ≤ h := by exact_mod_cast v.hh
  obtain ⟨h1,h2⟩ := v.hm_small
  have hel : exp l = m := exp_log (by positivity)
  have hlm : l ≤ (m:ℝ) := by linarith [show l ≤ (m:ℝ)-1 from log_le_sub_one_of_pos (by positivity)]
  have ht : (h:ℝ) ≤ l := by linarith [show 1000*(h:ℝ) ≤ l from v.hlog]
  have hu' : LeastPrimeBitBounds.harmonic U ≤ 16*l := by
    have e := reciprocal_primes m U hu
    exact e.trans (by unfold l at *; linarith)
  have hs : (boardFee h:ℝ) + 2*(6*m)*(1+LeastPrimeBitBounds.harmonic U) ≤ exp (7*h*l) := by
    have e : (boardFee h:ℝ) ≤ exp (6*h*l) := by
      unfold boardFee; push_cast
      calc
        _ ≤ (exp l)^(4*h+1) := by rw [hel]; gcongr; linarith
        _ ≤ _ := by rw [← exp_nat_mul,exp_le_exp]; push_cast; nlinarith
    have f : 2*(6*m)*(1+LeastPrimeBitBounds.harmonic U) ≤ exp (6*h*l) := by
      calc
        _ ≤ (m:ℝ)^2 * (m:ℝ)^2 := by
          apply mul_le_mul _ _ (by unfold LeastPrimeBitBounds.harmonic; positivity) (by positivity)
          · nlinarith
          · nlinarith
        _ = exp (4*l) := by rw [show 4*l = (4:ℕ)*l by norm_num, exp_nat_mul,hel]; ring
        _ ≤ _ := exp_le_exp.mpr (by nlinarith)
    apply (add_le_add e f).trans
    rw [← two_mul,show (2:ℝ) = exp (log 2) by rw [exp_log (by norm_num)],← exp_add,exp_le_exp]
    nlinarith [log_two_le]
  have hd : densityFee U (4*h) (6*m) ≤ exp (10*h*l + 16*l*exp (l/4)) := by
    have hd1 : (2*(6*m:ℝ))^(4*h) ≤ exp (8*h*l) := by
      calc
        _ ≤ (exp (2*l))^(4*h) := by
          rw [two_mul l,exp_add,hel]
          exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
        _ = _ := by rw [← exp_nat_mul]; push_cast; ring_nf
    have hd2 : ((4*h:ℕ):ℝ) ≤ exp l := by rw [hel]; push_cast; linarith
    have he : (4:ℝ)^(2*(4*h)+1) ≤ exp (l/4) := by
      rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,exp_two,exp_le_exp]
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left log_two_le (show 0 ≤ 2*(2*(4*(h:ℝ))+1) by positivity),
        show 1000*(h:ℝ) ≤ l from v.hlog,hh]
    rw [densityFee,exp_add]
    apply mul_le_mul _ (exp_le_exp.mpr ?_) (exp_pos _).le (exp_pos _).le
    · refine (mul_le_mul hd1 hd2 (by positivity) (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]; nlinarith
    · rw [mul_comm (16*l)]
      exact mul_le_mul he hu' (by unfold LeastPrimeBitBounds.harmonic; positivity) (exp_pos _).le
  apply (mul_le_mul hs (pow_le_pow_left₀ (fee_nonneg (by positivity) _ _) hd 2)
    (sq_nonneg _) (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  have hbig : 10^10*l^3 ≤ exp (l/4) := v.ample.1
  have h3 : 10^5*l ≤ exp (l/4) := by nlinarith [show l^2 ≤ l^3 from pow_le_pow_right₀ (by linarith) (by decide)]
  have h4 : exp (l/4) * exp (l/4) ≤ s0 m k := by
    rw [← exp_add,show l/4+l/4 = l/2 by ring]; exact v.half_le
  have h5 := mul_le_mul_of_nonneg_right h3 (exp_pos (l/4)).le
  have h6 := mul_le_mul_of_nonneg_right (ht.trans (by linarith : l ≤ exp (l/4))) (by linarith : 0 ≤ l)
  nlinarith only [h4,h5,h6,mul_nonneg (show 0 ≤ l by linarith) (exp_pos (l/4)).le]

lemma remainder_bound (ha : Feet k A B) :
    let d := depth m h
    2 * (6*(m:ℝ) * ((2:ℝ)^d * (2^(d-1))^2)^2)^(4*h) ≤
      (2:ℝ)^m * exp (-(A.card*h:ℝ)*log 2) := by
  intro d
  have hp := v.pos
  have hh : (256:ℝ) ≤ h := by exact_mod_cast v.hh
  have hl := v.large
  have dh : (128:ℝ)*h*d ≤ m := by exact_mod_cast v.depth_bounds.2.1
  have dl : 1000 * log m ≤ d := v.depth_bounds.2.2.2
  have da : (8:ℝ)*h*A.card ≤ d := by exact_mod_cast v.depth_large ha
  have hm := v.hm_small.2
  have h1 : (6:ℝ)*m ≤ exp (2*log m) := by rw [two_mul,exp_add,exp_log (by positivity)]; nlinarith
  have h2 : (2:ℝ)^(d-1) ≤ (2:ℝ)^d := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (2:ℝ)^1 * (exp (2*log m) * ((2:ℝ)^d * (2^d)^2)^2)^(4*h) := by rw [pow_one]; gcongr
    _ ≤ _ := by
      simp only [exp_two,← exp_nat_mul,← exp_add,exp_le_exp]
      push_cast
      have ea : (A.card:ℝ)*h ≤ d := by nlinarith
      have dg : (d:ℝ) ≤ h*d := by nlinarith
      nlinarith only [dh,ea,dg,mul_le_mul_of_nonneg_left dl (Nat.cast_nonneg (α:=ℝ) h),
        mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) m),log_two_le,
        mul_le_mul_of_nonneg_left log_two_le (show 0 ≤ (h:ℝ)*d by positivity),
        mul_le_mul_of_nonneg_left log_two_le (show 0 ≤ (A.card:ℝ)*h by positivity),hm]

lemma prime_error (ha : Feet k A B) :
    (4*h:ℝ)*(m+1+1)/2^(depth m h-1) ≤ (1:ℝ)/2^(h*A.card) := by
  let d := depth m h
  have hp := v.pos
  obtain ⟨h1,h2⟩ := v.hm_small
  have hd : 1000 * log m ≤ d := v.depth_bounds.2.2.2
  have hda := v.depth_large ha
  have hl := v.large
  have he : (8:ℝ)*h*A.card ≤ d := by exact_mod_cast hda
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have f : (4*h:ℝ)*(m+1+1) ≤ exp (3*log m) := by
    rw [show 3*log m = (3:ℕ)*log m by norm_num,exp_nat_mul,exp_log (by positivity)]
    nlinarith [show (m:ℝ)^2 ≤ (m:ℝ)^3 from pow_le_pow_right₀ (by linarith) (by decide)]
  apply (mul_le_mul_of_nonneg_right f (by positivity)).trans
  rw [exp_two,exp_two,← exp_add,exp_le_exp,Nat.cast_mul,Nat.cast_sub (by have := v.depth_bounds.1; omega),Nat.cast_one]
  change _ ≤ ((d:ℝ)-1)*log 2
  nlinarith only [hl,hd,he,log_two_le,mul_le_mul_of_nonneg_left half_le_log_two
    (Nat.cast_nonneg (α:=ℝ) d),mul_le_mul_of_nonneg_left log_two_le (show 0 ≤ (h:ℝ)*A.card by positivity)]

lemma collect (ha : Feet k A B) {F : ℕ → ℝ} {G : ℝ}
    (hfee : G ≤ exp (s0 m k/64))
    (ht : (∑ x ∈ range (2*2^m), raw F A B x ^ h) ≤
      (2:ℝ)^(2*(A.card+B.card)*h) *
        (2 * (6*(m:ℝ) * ((2:ℝ)^(depth m h) * (2^(depth m h-1))^2)^2)^(4*h) +
          (2*2^m)*G*((4*h:ℝ)*(m+1+1)/2^(depth m h-1) + (1:ℝ)/2^(h*A.card)))) :
    (∑ z, atSpine F A B z ^ h) ≤ 2^m * exp ((2*((A.card:ℝ)+B.card)-A.card/2)*h*log 2) := by
  have hba : (B.card:ℝ) ≤ 4*A.card := by exact_mod_cast ha.2.2.2.1
  have hha : (256:ℝ) ≤ h := by exact_mod_cast v.hh
  have h1 := v.prime_error ha
  have h2 : (1:ℝ)/2^(h*A.card) = exp (-(A.card*h:ℝ)*log 2) := by
    rw [exp_two,one_div,← exp_neg]; congr 1; push_cast; ring
  have hi : 1 ≤ exp (s0 m k/64) := one_le_exp_iff.mpr (by linarith [v.logsmall,v.large])
  apply (full_to_spine F ha.1 h).trans
  apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans
  have er := v.remainder_bound ha
  dsimp only at er
  have ho := h1.trans_eq h2
  apply le_trans (b := (2:ℝ)^(A.card+B.card)*((2:ℝ)^(2*(A.card+B.card)*h) *
      (2^m * exp (-(A.card*h:ℝ)*log 2) +
        (2*2^m)*exp (s0 m k/64)*(exp (-(A.card*h:ℝ)*log 2)+exp (-(A.card*h:ℝ)*log 2)))))
  · gcongr; exact h2.le
  have bound : 2^m * exp (-(A.card*h:ℝ)*log 2) +
        (2*2^m)*exp (s0 m k/64)*(exp (-(A.card*h:ℝ)*log 2)+exp (-(A.card*h:ℝ)*log 2)) ≤
        2^3 * (2:ℝ)^m * exp (s0 m k/64) * exp (-(A.card*h:ℝ)*log 2) := by
    nlinarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ (2:ℝ)^m*exp (-(A.card*h:ℝ)*log 2) by positivity),
      show 0 ≤ (2:ℝ)^m*exp (-(A.card*h:ℝ)*log 2) by positivity]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound (by positivity)) (by positivity)).trans
  simp only [exp_two,← exp_add,exp_le_exp]
  push_cast
  have ha' : (1:ℝ) ≤ A.card := by linarith [v.logsmall,v.large,ha.2.1]
  have h3 := mul_le_mul_of_nonneg_right hha (Nat.cast_nonneg (α:=ℝ) A.card)
  nlinarith only [ha.2.1,hba,ha',h3,log_two_le,mul_le_mul_of_nonneg_left half_le_log_two
      (show 0 ≤ (A.card:ℝ)*h by positivity),
    mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α:=ℝ) A.card),
    mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α:=ℝ) B.card)]

end Valid
#print axioms Valid.collect
end RandomizedDivisorBounds
